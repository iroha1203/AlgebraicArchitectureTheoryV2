# Lean PR の統合と再開

## 共有ファイルの順番

- 実装を割り当てる前に、公開入口・公理監査などの予定パスを tracking Issue の各作業に添える。親がパスごとに先行 PR と後続を決める。複数パスをまたぐときは依存順を統一し、相互待ちを作らない。
- PR 作成前と再開時に、同じ base ブランチの open PR（draft 含む）の変更パスを全件取得する。手元の未公開作業も含め、予定と実際の共通部分を確認する。取得漏れは重複なしと扱わない。

```bash
gh api --paginate "repos/{owner}/{repo}/pulls?state=open&base=main&per_page=100" --jq '.[] | [.number,.head.sha,.draft]'
# pr は調べる相手の PR 番号
gh api --paginate "repos/{owner}/{repo}/pulls/$pr/files" --jq '.[] | .filename, (.previous_filename // empty)'
```

自分の PR は除き、各相手について取得前後で head が変わったら取り直す。ローカルに相手の head がある場合は [単体記録の集計](performance.md#単体記録の集計) の `--peer` でも突き合わせる。GitHub のファイル一覧が途中で切れる大きな PR は取得した commit の差分で補う。

- 共通の入口・監査ファイルは先行する1件だけが編集して統合待ちに入る。後続は独立した証明・単体検証と登録予定名の準備を進める。先行 PR の実マージ確認後に最新 main へ同期し、差分を作り直す。他の系列は並行してよい。
- 既存の滞留 PR が競合したら、同期前の共通祖先に対する各側の追加・削除を分ける。追加だけなら import と監査対象の完全修飾名を重複数込みで照合し、既存の順序・両側の追加・末尾の区切りと閉じ括弧・監査命令を確認する。削除や意味変更を単純に併合しない。差分が変われば [review-pr 手順6](../../review-pr/SKILL.md#手順) に従って再査読する。

## CI とマージ

マージ実行側が扱う。`pr` は対象 PR 番号。内容査読は並行して進める。CI だけを理由に正式査読を増やさない。

1. 対象 PR の最新 base を B、査読・投稿済みの head を H として固定する。PR が既に閉じていたら状態と実マージの有無を確認し、再マージしない。対象 workflow・保護規則から必要な検査を列挙し、PR の全検査の完了と成功を確認する。SHIGURE の変更では専用の build とカーネル監査が実際に実行されたことを step まで確認する。
2. 現在の仮マージと、実際に検査した commit をそれぞれ取得する。下記は GitHub Actions の SHIGURE job の例。`run` と `job` は対象検査の URL、`tested` はその実行の `Select SHIGURE validation` の `HEAD_SHA` から得る。

```bash
gh pr view "$pr" --json state,isDraft,baseRefOid,headRefOid,mergeStateStatus,statusCheckRollup
gh pr checks "$pr" --watch
gh api "repos/{owner}/{repo}/commits/refs/pull/$pr/merge" --jq '[.sha,.commit.tree.sha,.parents[].sha]'
gh run view "$run" --job "$job" --log
gh api "repos/{owner}/{repo}/commits/$tested" --jq '[.sha,.commit.tree.sha,.parents[].sha]'
```

3. 仮マージの親が順に B・H であることを確認し、tree を T とする。統合結果を検査する job は実行対象も同じ両親・同じ T が必要。仮マージの ID だけが再生成された場合も両方を照合する。head を検査する外部サービスは H への紐付けを確認する。空の一覧、旧 head の成功、未登録・進行中・必須検査の省略、実行対象が分からない結果でマージしない。チェック件数や watch の終了値だけでは判定しない。
4. 実行直前に B・H・T、監査コメント、全検査とマージ可否を再取得する。変化があれば同期と該当する確認に戻る。権限がある場合に限り `gh pr merge "$pr" --merge --delete-branch --match-head-commit "$H"` で1件ずつ統合する。
5. GitHub の `mergeCommit.oid` から実マージを取得し、親 B・H、tree T、最新 main に含まれることを照合する。相違があれば依存する統合を止め、差分と再検証結果を記録する。PR と main の性能は [別々に記録する](performance.md#ci-時間の悪化防止と節目の振り返り)。

中断時は PR ごとに B・H・T、検査した commit、検査名・結果と URL、マージ後の commit・tree を保存する。未取得項目は未確認と記し、再開時には現在の状態と照合する。
