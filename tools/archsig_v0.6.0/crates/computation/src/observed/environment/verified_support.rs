//! `Support` DAG の検証済み部分木追跡（`Environment` の不変入力表に対する O(1) 再検証）。

use super::*;
use std::collections::HashSet;

/// 単一 `Environment` 内で保持する検証済み `Support` ノード数の上限。
/// 上限到達時は集合と保持 `Arc` を一括解放するため、アドレス再利用（ABA）は発生しない。
const MAX_VERIFIED_SUPPORTS: usize = 131_072;

#[derive(Default)]
pub(super) struct VerifiedSupportCache {
    ids: HashSet<usize>,
    /// `Arc<Expression>` の強参照を保持し、検証済みポインタのアドレス再利用（ABA）を防ぐ。
    retained: Vec<Support>,
}

impl VerifiedSupportCache {
    fn contains(&self, support: &Support) -> bool {
        self.ids.contains(&support.ptr_id())
    }

    fn insert(&mut self, support: Support) {
        let id = support.ptr_id();
        if self.ids.contains(&id) {
            return;
        }
        if self.ids.len() >= MAX_VERIFIED_SUPPORTS {
            self.ids.clear();
            self.retained.clear();
        }
        self.ids.insert(id);
        self.retained.push(support);
    }

    #[cfg(test)]
    pub(super) fn len(&self) -> usize {
        self.ids.len()
    }
}

impl Environment<'_> {
    fn validate_support_fact(&self, fact: &Fact) -> Result<(), ValidationFailure> {
        self.tick()?;
        self.fact(fact)?;
        if fact.field.is_some() && fact.atom.is_none() {
            return Err(internal!("未観測 slot を support Atom にしている").into());
        }
        self.tick()?;
        Ok(())
    }

    /// `validate_node_inputs` における `node.support` の全 Fact 照合を行う。
    /// 読取り記録（`primitive_reads` / `missing_slot_reads`）およびテスト中断プローブが非活性の間は、
    /// 不変の `Support` DAG を後順走査して検証済み部分木のみキャッシュし、反復時の O(N^2) 展開を解消する。
    pub(super) fn validate_node_support(&self, node: &Node) -> Result<(), ValidationFailure> {
        let composed_local = matches!(
            node.rule,
            Rule::OrdinarySource(_)
                | Rule::OrdinaryValue(_)
                | Rule::OperandValue(_)
                | Rule::BinderValue(_)
                | Rule::FieldSource(_)
                | Rule::FieldValue { .. }
                | Rule::InSet
                | Rule::InMember { .. }
                | Rule::InDomain
                | Rule::Construction(
                    "ordinary_evaluation" | "field_evaluation" | "alias_evaluation"
                )
        );
        // 継承した支持handleの直葉は、このnodeが導入したFactとは限らない。
        // binder/alias/In memberのcollection葉をここで再走査しない。
        // 局所規則は実依存を独立認証する。terminal FactはFieldValueが導入し、
        // FieldEvalはその実valueRefを認証する（Missing時の継承葉も再走査しない）。
        if matches!(node.rule, Rule::FieldValue { .. }) {
            for fact in node.support.direct_facts() {
                self.validate_support_fact(fact)?;
            }
            return Ok(());
        }
        if composed_local {
            return Ok(());
        }
        self.validate_support_dag(&node.support)
    }

    pub(super) fn push_support<C: Extend<Fact>>(
        &self,
        support: &Support,
        out: &mut C,
    ) -> Result<(), ValidationFailure> {
        support.extend_into(out, &self.control)
    }

    pub(super) fn has_field_support(&self, support: &Support) -> Result<bool, ValidationFailure> {
        support.any_fact(&self.control, |f| f.field.is_some())
    }

    pub(super) fn validate_support_dag(&self, root: &Support) -> Result<(), ValidationFailure> {
        let skip_cache = self.state.primitive_reads.borrow().is_some()
            || self.state.missing_slot_reads.borrow().is_some()
            || {
                #[cfg(any(test, feature = "test-support"))]
                {
                    self.control.has_probe()
                }
                #[cfg(not(any(test, feature = "test-support")))]
                {
                    false
                }
            };
        if skip_cache {
            let legacy_facts = root.materialize(&self.control)?;
            for fact in &legacy_facts {
                self.validate_support_fact(fact)?;
            }
            return Ok(());
        }

        self.tick()?;
        if self.verified_supports.borrow().contains(root) {
            return Ok(());
        }

        // 後順（post-order）の非再帰 DFS:
        // 直葉 Fact と全子 factor の検証がすべて成功した後でだけキャッシュへ登録する。
        let mut stack: Vec<(Support, bool)> = vec![(root.clone(), false)];
        let mut entered: HashSet<usize> = HashSet::new();
        while let Some((current, ready_to_commit)) = stack.pop() {
            self.tick()?;
            if ready_to_commit {
                self.verified_supports.borrow_mut().insert(current);
                continue;
            }
            if self.verified_supports.borrow().contains(&current) {
                continue;
            }
            if !entered.insert(current.ptr_id()) {
                continue;
            }
            for fact in current.direct_facts() {
                self.validate_support_fact(fact)?;
            }
            stack.push((current.clone(), true));
            for factor in current.factors().iter().rev() {
                self.tick()?;
                if !self.verified_supports.borrow().contains(factor) {
                    stack.push((factor.clone(), false));
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use archsig_input::archmap::FactData;
    use archsig_input::input::{InputSources, check_inputs};

    fn sample_inputs() -> CheckedInputs {
        let def = r#"{
          "format": "archsig.atom-definition/1",
          "semantics": "archsig/0.6.0",
          "vocabularies": [{
            "semantics": "archsig/0.6.0",
            "namespace": "SupT",
            "version": "1",
            "dependencies": [],
            "declarations": [{
              "kind": "entity",
              "name": "SupT.Node",
              "meaning": "node",
              "parameters": [],
              "fields": [
                {"name": "ok", "type": "Z", "meaning": "ok"},
                {"name": "miss", "type": "Z", "meaning": "miss"}
              ],
              "alignments": []
            }]
          }]
        }"#;
        let defs = archsig_input::definition::check_definitions(&[("def0", def.as_bytes())])
            .expect("valid defs");
        let digest = defs.vocabularies()["SupT"].digest.clone();
        let law = format!(
            r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading SupR {{
  use vocabulary SupT version "1" digest "{digest}";
  law required p(n: Node): n.ok >= 0;
}}
"#
        );
        let map = format!(
            r#"{{
              "format": "archsig.archmap/2",
              "semantics": "archsig/0.6.0",
              "vocabularies": [{{"namespace": "SupT", "version": "1", "digest": "{digest}"}}],
              "sources": [{{"id": "src0", "uri": "file://a.rs", "revision": "r1", "digest": "sha256:0000000000000000000000000000000000000000000000000000000000000000"}}],
              "origins": [{{"id": "o0", "mode": "observed", "kind": "static_analysis", "method": "m", "locations": [{{"source": "src0", "path": "a.rs", "span": [0, 1]}}]}}],
              "snapshots": [{{
                "id": "s0",
                "origin": "o0",
                "subjects": [{{"id": "n0", "type": "SupT.Node", "origin": "o0"}}],
                "atoms": [{{"id": "a0", "subject": "n0", "field": "SupT.Node.ok", "value": "1", "origin": "o0"}}]
              }}]
            }}"#
        );
        let sources = InputSources::from_bytes(
            vec![def.as_bytes().to_vec()],
            law.into_bytes(),
            map.into_bytes(),
        );
        check_inputs(sources, &Control::unlimited()).expect("checked inputs")
    }

    #[test]
    fn verified_support_dag_caches_valid_subtrees_and_rejects_tampered_or_missing_slots() {
        let inputs = sample_inputs();
        let env = Environment::new(&inputs, &Control::unlimited()).unwrap();
        let subj_fact = Fact::from(FactData {
            snapshot: "s0".into(),
            subject: "n0".into(),
            field: None,
            atom: None,
        });
        let known_fact = Fact::from(FactData {
            snapshot: "s0".into(),
            subject: "n0".into(),
            field: Some(env.input_name("SupT.Node.ok").unwrap()),
            atom: Some("a0".into()),
        });
        let missing_slot_fact = Fact::from(FactData {
            snapshot: "s0".into(),
            subject: "n0".into(),
            field: Some(env.input_name("SupT.Node.miss").unwrap()),
            atom: None,
        });
        let bogus_atom_fact = Fact::from(FactData {
            snapshot: "s0".into(),
            subject: "n0".into(),
            field: Some(env.input_name("SupT.Node.ok").unwrap()),
            atom: Some("wrong_atom".into()),
        });

        let base = Support::from(vec![subj_fact]);
        let valid = Support::sum(vec![known_fact], [base.clone()]);
        env.validate_support_dag(&valid).unwrap();
        assert_eq!(env.verified_supports.borrow().len(), 2);
        // 2 回目はキャッシュヒットし新規エントリは増えない。
        env.validate_support_dag(&valid).unwrap();
        assert_eq!(env.verified_supports.borrow().len(), 2);

        // 未観測 slot を含む改ざん Support はキャッシュ済み子を含んでいても必ず拒否され、
        // 失敗ノード自体はキャッシュに登録されない。
        let with_missing = Support::sum(vec![missing_slot_fact], [valid.clone()]);
        assert!(env.validate_support_dag(&with_missing).is_err());
        assert_eq!(env.verified_supports.borrow().len(), 2);

        // 存在しない atom ID を含む改ざん Support も必ず拒否される。
        let with_bogus = Support::sum(vec![bogus_atom_fact], [valid.clone()]);
        assert!(env.validate_support_dag(&with_bogus).is_err());
        assert_eq!(env.verified_supports.borrow().len(), 2);

        // primitive_reads 記録が有効なときはキャッシュをバイパスし全 Fact の読取りが記録される。
        let guard = env.state.primitive_reads.scoped(Some(BTreeSet::new()));
        env.validate_support_dag(&valid).unwrap();
        let recorded = guard.restore().unwrap();
        assert!(recorded.iter().any(|f| {
            f.subject == "n0"
                && f.field.as_ref().map(|n| n.as_str()) == Some("SupT.Node.ok")
                && f.atom.is_none()
        }));
    }
}
