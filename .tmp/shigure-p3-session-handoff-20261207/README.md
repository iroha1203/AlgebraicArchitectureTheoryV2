# SHIGURE P3 — 2026-12-07 セッション切替の唯一の入口

ユーザーの新しい指示により実装・新規PR・査読/マージへの進行を停止して保存した。PRD未完了。次セッションは **Phase 2** から継続する。Phase 1には戻らない。今回の再開後成果は再利用する。再開前WIP・閉PR #6722/#6731・旧checkpointの閲覧/再利用禁止は維持する。

## 最新main・達成

GitHub mainをAPIで確認: `4ab366f0a4460136591ac3d54f6e55cefe897aab`。前の証明土台 `d293cff56eac5b937096493282cc2618ee13fb68` との差27commitについて、Git objectを直接比較し、Formal、Formal.lean、docs/aat、対象PRD、lean-prd-loop/math-lean-review/review-pr、.github/workflowsのtree/blobが完全同一と確認した。証明側の達成は変わらず **8/14: AC03–04、AC08–13**。根拠入口はtracking #6684 comment7471977180、完了PATH/TR PR #6893の内容監査7471920047と独立マージ条件7471934244。残りAC01–02、05–07、14。最終4lane未開始。20 work packageのうち残担当SEM-M1/CAN2/COND2/D3＋最終統合・監査が必要。マージ数・leaf受理数は達成数ではない。

## 保存場所・復旧

4 worktreeはそのまま残し、専用退避ブランチへ切り替えてWIPコミットに保存した。既存PRブランチやmainの履歴は変更しない。

| 担当 | worktree | 退避ブランチ | WIP commit |
| --- | --- | --- | --- |
| M1 | `/private/tmp/aat-p3-6701-m1` | `codex/p3-handoff-20261207-m1` | `fef5517aa689ec6d64a16a7879758debfe92c50c` |
| CAN2 | `/private/tmp/aat-p3-6708-can2` | `codex/p3-handoff-20261207-can2` | `f865e03caaab61dbdf3815e4d89f0e63cd8459c9` |
| COND2 | `/private/tmp/aat-p3-6709-cond2-finite` | `codex/p3-handoff-20261207-cond2` | `02c19918f4d07ce0eb9b9c2f50eabc9d0bd1a47e` |
| D3 | `/private/tmp/aat-p3-6710-d3` | `codex/p3-handoff-20261207-d3` | `8f7b118c384bc1ca6d6a22e7e939a17f9def3e24` |

元branch/HEAD・保存対象の全ファイルは `saved-worktrees.json` と `manifest.json`。全4 worktreeのtracked/untracked statusは保存後clean。WIP commitは不完全・失敗中のsourceも含み、build成功/完了の証拠ではない。

- `sources.tar.gz`: 4WTの差分＋Scratch、M1/D3 overlayの全実source、11の現担当draft root、担当関連の外部rootファイル。SHA256 `04970bbd36e659c6d8f1533d250d799e87f60e68a40c07a2aed9cd4b0b2bbdec`。
- `evidence.tar.gz`: 現再開ループの `.tmp/shigure-p3-restart` のsource/receipt/log/immutable archive/harness。SHA256 `2a638ccb667d22c5db417647d4eda0bf74f8321221856561d13c3b31d70e98c5`。
- `manifest.json`: アーカイブ中5813ファイルの元path・SHA256・サイズ・保存relative path。symlinkの参照先は別表。生成olean/cacheは保存対象外、元のWT/overlayは残している。
- `verification-index.json`: 保存sourceのSHAに一致する372 receiptを索引化。normal・exit0・30秒以内・source不変の145件をleaf証拠と区別。診断/失敗/timeout/過去版は受理に付け替えない。これは正式査読でも依存の最終一括受理でもない。
- `.tmp/shigure-p3-restart/phase2-state.json` の **latest_checkpoint_current** は詳細履歴入口だが、このREADMEと `saved-worktrees.json` がセッション切替後の最新状態。旧top-level/historical値は混在しているので優先しない。

新セッションが同workspaceなら現ファイルを使う。tmpが失われた場合はまずsource/evidence tarを安全な新ディレクトリへ展開してmanifest SHAを照合し、worktrees/<担当>、external/<元root>、external-root/から元pathに戻す。Git branchから担当WTを再作成し、sourceを確認してからoverlayを復元する。ビルドartifactは必要な前段から単一Leanで再生成する。古いoleanを未検証の新sourceの証拠にしない。

**M1はWTのFormalよりoverlayが新しい。** `/private/tmp/aat-p3-m1-native-first-overlay` の実source＋receiptが現在の作業対象であり、WTのWIP commitだけを最新実装と解釈しない。D3のsource14五ファイルは既にoverlayからWTへ同SHAでpromotion済み。

## 固定手順

現行SKILLがPRDの古い手順に優先する。通常PR正式査読は数学1＋Lean1の独立2lane、最終PRD完了gateのみ独立4lane。CI状態は内容Mergeable/Hold/Blocked/再査読条件へ混ぜず、親の独立したマージ条件で扱う。PR6859 comment7451494127の初版違反は訂正済み、現物API再確認済み。

Leanは全体で1プロセス、`/private/tmp/aat-p3-lean.lock`、LEAN_NUM_THREADS=1、normal leaf30秒以内（保護deadline35秒）。集約/全ファイルloop/フルbuild・資源上限引上げは禁止。workerにはLean/Git/GH/WT/overlay変更をさせず、外部候補のみ重複なく割り当てた。親が1ファイルずつ検証する。trace到達やmetadata成功は数学moduleの核受理ではない。

## 残義務と直近の受理/失敗

### SEM-M1 #6701 / PR #6867 R1中心指摘修正中（AC01–02）

実fixed dataの全独立モデル/全H・原σ・指定retained方式・係数/全Ctx・単位合成整合が要求。最新の一次仕様focused確認で、ambient忘却後のwhole unit/towerだけでは指定fixed-fiber coefficient pseudofunctorが未完成と判明した。qのforgetはfaithfulのみ、Full/liftを仮定しない。既存TensorTheorySemantics.bundled / SpecifiedTensorDomainFamily.bundledの完成した**unfixed**係数擬関手を再利用し、具体data-Iso strict-fiber再固定→指定fiberの係数族/ηκχと整合→既changeFamily/changeNerveFamilyへ接続する。

受理中核（sourceはoverlay Formal/SHIGURE/Part3/SemanticChanges/）:

| source | SHA先頭 | normal秒 | 状態 |
| --- | --- | ---: | --- |
| NativeFixedTensorTotalConsumers.lean | a2185b65 | 23.58 | literal obj工場、旧Functor eq=rfl guard受理 |
| NativeFixedRetainedTotalConsumers.lean | ce160730 | 22.53 | Pure/Specified literal obj、旧値guard受理 |
| NativeFixedRetainedContextConsumers.lean | 93faca1e | 29.76 | 実Ctx＋3iso alias公開化受理 |
| NativeFixedFiberConsumers.lean | e1aaf5ba | 20.37 | unit/tower base-square73行の移設、同QName/型/body |
| NativeFixedTensorCoefficientCoherence.lean | 23b17670 | 24.29 | 実wholeNativeUnit成分をproper408へ統合受理 |
| ScratchM1Pure/WholeTowerExplicitProofIndicesConsumer.lean | d4bd45d1 | 19.40 | 実whole tower成分208行受理、proper未統合 |
| ScratchM1Pure/PureContextIsoGenericPrefix.lean | 159e4b66 | 20.34 | 汎用3iso貼合せ55行受理 |

直近未受理と次の限定検証:

1. data-Iso再固定 `ScratchM1Pure/NamedTensorDataIsoNativeConsumers.lean` 最新290行V3 SHA `2bb619ee8274f34c4fd915c1cbd3aec50f10f96d916f00e8aa4aefe782aa3181` **未検証**。旧V2 631d6b9fは12.78秒exit1、soleL157 dependent rewrite。V3はその箇所だけcongrArg/等号合成へ修正。他のmodel/Law構成・非rfl nativeUnit/Tower consumer保持。V3 normal→全Hの共役functor→上記固定fiber正規化。
2. raw Specified retainedにはglobal `AdmissibleDiagrams data` を追加条件として要求できない。各retained signature/dataに既存admissible/isEmpty/coefAPIを適用し、元actualYからlocal h_iだけ内部生成する。`ScratchM1Spec/SpecifiedRetainedRawLocalAdmission.lean` 最新136行V2 SHA `180bc67ccff7ebfb6cad0e0a66a05ed7154b839f424637b9d9778b5d73703084` **未検証**。旧135は18.71秒soleL120：抽象∃Cのobj equalityはHom型をdefeq化しない。V2は出力objects等式によるeqToHom平方を全Hへ明記、caller追加条件0。これを受理してから全J係数/χ/整合へ。元σ正負例160/87はraw-original-entryに保持。
3. actualCtx `ScratchM1Pure/PureContextIsoActualConsumer.lean` f8826eaa80行は35.09秒timeout/error0。generic55だけ受理、実componentの核滞留未解消。元strictFunctorEq/HEq追加要求ルートは撤回、必要なNatIso component/faithful反映へ。χの自然性だけで単位/合成整合を完了にしない。
4. 旧Specified scalar V5 50921f9e463/SpecifiedCtx diagnostic175は未検証。旧global-admissibility routeを完成扱いせずlocalAPIを接続してから再利用を判断。

M1 proper source数は現計画29＋指定Ctx予定1で上限30を管理。正式R2/新pushは未実施。focused memoはexternal-root/aat-p3-m1-coefficient-strength-focused.md。

### CAN2 #6708（AC05）

元candidate point/全variable GL/cocycleから実元模型をglueし、original marks/parameter/extra eq/unit/shared fixedFを保持する。全H/比較/逆・往復・係数/Ctx自然性が必要。原任意環・rank0/rectangularαを維持、fixedsortだけstated共有恒等、variableGLを1へ縮めない。

受理基礎22 properのうちEndpoint444 SHA60da8477 normal9.27、NativeDescentCore93679115dc519.14、LocalPoint322a6aa63d814.97、OriginalFixedModel12618c9151818.91、LocalGL13271b50118.13等を再利用。詳細receiptは索引。

GlobalPointModel V10 canonical621 SHA318a6793とprefix378812ee851は未受理。prefixは35.04秒timeout/error0、import17.2/elab2.24/type1.09/serialization6.56・fullprofile出力まで到達。次は同bodyを分けた **ScratchCAN2/PolynomialCandidateFramePastingPrefix.lean 75 SHA8d52d151… → PolynomialCandidateGlobalPointActualPrefix.lean318 SHAa4498af9…** を順にnormal。両方WTにstaged未検証。元body/type再組立一致、未使用重importのみ除去。受理後unit/cocycle/full621後半へ。

その後原pathLaw `ScratchCAN2/SpecRelationHarness.lean`447 a3586159（未検証）、canonicalChartEndpoints441 ade448b1（旧版のみ受理）、original full-P非恒等GL正負例35296de2cd4（externalのみ未検証）。各pathはmanifest参照。例をglue/往復完成の代用にしない。

### COND2 #6709（AC06）

同じa_R・全原τ/α/比較・矩形GL/元評価多項式・原eq/unit/witnessを保持し、有限自由point↔原solution/conditional category・whole Ctx・evaluation自然性・二段終端を結ぶ。local-free版はCAN2の完成descent後。

受理: canonicalExamples222 9bfb860c19.41（全元条件、正負例）、LociPoints330547ea30116.68（全Σ往復）、Consumer339cf5c31af17.07、FixedContextCore137a3d5f74015.39、LawNaming75186eadd317.38、LawNamingConnection156c1c4059e17.24（既reindexDerivationCoreから同Law/Interpretation/primitive、finitePi rfl）。

未達gate: LociFinal1070652f77d35.09timeout/error0。正確split Generic62e0ee89ac12.71受理、actualGood79ee83915635.10timeout0error。次候補は外部 `aat-p3-cond2-finite-free/FinitePolynomialConditionalAffineGoodObjectsV1.lean`37 SHA6d5ae4a0…→ `FinitePolynomialConditionalAffineLociGoodObjectV2.lean`50 SHA5dcaa02a…、plain value関数のgeneric同値へ具体category推論を除去、**まだWTへstage/核検証していない**。元公開statement/allinputs同一。受理してfinal equivalenceへ。

WholeCtx段はWT ScratchCOND2/OriginalFixedLawNamingFunctor-gate-v4.lean262 6adb7808→OriginalFiniteFixedContextIdentification-gate-v6.lean481c84ead6eがstaged未検証。固定代表内endpoint functor18892a71f24はexternal-only未検証、crossτ/eval/finalconditional全体の代用にしない。RemainingEndpointIntegration-design-v2.mdが既API→残output対応。NaturalModelsとscheme選択familyを同一名でcastせず、実framedSpec realization/readbackが必要。

### D3 #6710（AC07）

一般全J/H/係数/原図式record/条件付き移送はsource14五ファイルを全て受理しWTへ同SHA promotion済み:
Light358e46361cd17.55、Heavy1132bdb8fbcf26.58、Context80388619ccc28.80、Integration32304107ef620.22、Point216996915a114.59。巨大SupportedContextはSyntax773/Comparisons1440/Contexts1219にbody同一の物理分割で各30秒以内、旧globalLightはmain版へ復元済み。

source15のgenuineExecution/全originalΓreader・canonicalHV/richCAN1/wholeκ/全Ctx最終接続が残る。ExecutionRootV16 17528378ea77.96、ReaderHostV27 195556b100015.97、ReaderSemanticHostV30630a32a1ea14.72受理。wholeflipV32 10217b0de6a35.17timeout。正確split GenericHost43cb47124217.28受理、NativeHost37d32c1dd035.25timeouterror0でactualNatTrans constructorが根。

次は **ScratchD3/ReaderGeneratorAppHostV33.lean27 e770785a… → ReaderGeneratorNaturalityHostV33.lean32 40a621b3… → ReaderGeneratorNativeHostV33.lean31 3c556fdd…** の順（3本ともWT staged未検証）。actual appの型登録→同Host自然性をopaque theorem→record内tactic0へ切分け。generic43は再利用。受理後flip/allpath自然性/元reader APIへ戻す。metadata AST3071df3e15e23.25は型同一の診断のみ、数学NatTrans受理ではない。

## 完走への依存と再開順

4担当は依存しないsource reasoningを並列化し、核検証だけ親が単一queueで行う。M1 actual normalized fixedfamilyとrawlocal admissionを優先しながら、CAN2のglueprefix、COND2のGood-object、D3のactualreaderを互いの待ち時間で回す。未受理interfaceを前提に大規模実装を増やさない。CAN2完成後COND2local-freeを接続し、各担当の原文残条件・全比較/逆/自然性を閉じてから共有入口/監査を最新mainで編集する。各PRの通常2lane内容査読→親の別CI mergegate→mainの全14AC確認→最終独立4lane→PRD削除/Issue同期が残る。局所leaf・WIP・中間PRでACを閉じない。

全担当は保存時completed、親のliveLean/session0、lock idle確認済み。新実装・新PR・レビュー開始・マージは保存指示以降行っていない。
