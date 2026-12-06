# 型付き結果

## 1. result.json

result.jsonは依頼された検査・計算の成果物を表す。実行失敗のエラーは
[実行 §5](execution.md#5-ファイル操作と出力)の標準出力のreceiptへ返す。
エラーを記録するためだけのresult.jsonは生成しない。反証・未決・検査済みの部分成果は計算結果として保持する。

出力はUTF-8のJSON。未知欄、重複key、`null`を許さない。`?`は省略可能な欄、
`T[]`は有限array、`Nat`・`Id`・`QName`・`Digest`・原始型`P`は[入力](inputs.md)に従う。
Pは同文書のTypeの別名であり、宣言metadataではOwnedを許し、具体値では束縛後のRef型へ解決する。
`DecimalNat`は`0|[1-9][0-9]*`の文字列。以下のrecordは記した欄だけを持つ。

```text
Result = {
  format:"archsig.result/4", semantics:"archsig/0.6.0",
  producer?:{version:String,build:String}, command:"check"|"run",
  status:RunStatus, exit_code:Nat, inputs:InputIdentity[],
  declarations?:DeclarationInfo[], vocabularies?:{manifest:Vocabulary,digest:Digest,location:Location}[],
  requests:Request[], answers:SavedAnswer[], nodes:SavedNode[], issues:Issue[],
  reuse?:{requested:Bool,accepted_nodes:Nat,recomputed_nodes:Nat,rejected:Issue[]},
  warnings?:Issue[]
}
RunStatus = "complete"|"partial"|"invalid"|"unsupported"|"interrupted"|"error"
SavedAnswer = {id:String,status:Decision,outputs:{Field:Ref},claim?:Ref,
               applicability?:String,counterexamples?:Ref[],evidence?:Ref[],reasons:Issue[],scope:Scope}
SavedType = Type | "Counterexample" | "EvaluationResult" | "ShigureOutcome"
SavedNode = {id:String,type:SavedType,state:"value"|"blocked",value?:Payload,
             partial?:Partial,conditions:Ref[],judgment?:SavedJudgment,reasons:Issue[]}
SavedJudgment = {status:Decision,counterexamples?:Ref[],evidence?:Ref[],reasons:Issue[]}
InputIdentity = {id:Id,kind:"atom_definition"|"archmap"|"law",state:"read"|"unread",
                 bytes_digest?:Digest,model_digest?:Digest,path?:String}
DeclarationInfo = {name:QName,kind:DeclarationKind,parameters:Parameter[],
                   fields:Parameter[],returns?:Type,role?:Role,
                   location:Location,dependencies:QName[],vocabularies:VocabularyBinding[],
                   resolution:{references:{location:Location,name:QName}[],
                     expressions:{kind:"guard"|"body"|"read"|"relation_left"|"relation_right",
                                  location:Location,type:Type}[],supplied:DeclarationRule[]}}
DeclarationRule = {rule:"guard_true",location:Location}
                | {rule:"same_name_alignment",location:Location,pairs:[QName,QName][]}
                | {rule:"local_declared"|"local_support",location:Location}
DeclarationKind = "reading"|"entity"|"arrow"|"correspondence"|"data"|
                  "view"|"law"|"local"|"change"|"relation"
Parameter = {name:String,type:Type}
Role = "required"|"optional"|"derived"
Request = {id:String,text:String,kind:QuestionKind,head:Selector,
           arguments:{name:String,value:Selector,origin:"explicit"|"defaulted"}[],
           defaults:RequestDefault[],dependencies:String[]}
RequestDefault = {rule:"observed_environment"|"required_laws"|"identity_change"|"no_law_check"}
               | {rule:"universal_parameters",declaration:QName,parameters:String[]}
Selector = {kind:"declaration",name:QName}
         | {kind:"subject",snapshot:Id,subject:Id}
         | {kind:"answer",id:String,path:(String|Nat)[]}
         | {kind:"enum",value:String} | {kind:"degree",value:Nat}
         | {kind:"ordinal",value:DecimalNat}
Answer = {id:String,status:Decision,outputs:{Field:Ref},claim?:Ref,
          evidence:Ref[],reasons:Issue[],scope:Scope}
Decision = "established"|"refuted"|"undetermined"
Ref = {node:String}
Node = {id:String,type:Type,state:"value"|"blocked",value?:Payload,
        partial?:Partial,rule:Rule,arguments:Ref[],
        conditions:Ref[],evidence:Ref[],judgment?:Judgment,scope:Scope,reasons:Issue[]}
Judgment = {status:Decision,evidence:Ref[],reasons:Issue[]}
Rule = {kind:"definition"|"subject"|"atom"|"law",location:Location}
     | {kind:"construction",name:Construction,path?:(String|Nat)[]}
Partial = {entries:{path:(String|Nat)[],value?:Ref,reasons:Issue[]}[]}
Scope = {readings:QName[],snapshots:Id[],modes:("observed"|"proposed"|"specification")[],
         domain:"finite_model"|"all_assignments"|"candidate_space"|"all_completions"|"shigure_presentation",
         quantifiers:Quantifier[],assumptions:Ref[]}
Quantifier = {kind:"forall"|"exists",name:String,type:Type,domain?:Ref}
FactPointer = {snapshot:Id,subject:Id,field?:QName,atom?:Id}
Location = {input:Id,pointer?:String,span?:[Nat,Nat],line?:Nat,column?:Nat}
Issue = {code:IssueCode,message:String,location?:Location,request?:String,
         dependencies:Ref[],missing:FactPointer[],details:IssueDetails}
```

`command=check`ではproducerと固定reuse metadataを持ち、answers/nodesは空とする。
`command=run`ではこれらの欄を持たず、SavedAnswerとSavedNodeを使う。
保存するのは回答から到達する値・条件・反例とその参照である。
保存専用のCounterexampleのPayloadはEvidenceのcounterexample・completion_pair・separating_pairの値、
EvaluationResultのPayloadはEvaluationを下表の欄へ射影した値とする。
上記のAnswer・Node・Judgment・Rule、および以降の型付き構成は核が検査する表現を定める。
保存時は次の射影を適用し、元の三入力と同じsemanticsから内部構成を再検査する。

| 内部の検査表現 | runの保存表現 |
| --- | --- |
| nodeのrule・arguments・evidence・scope・support | 欄を持たない。値の参照とconditionsは保持する |
| 証明Evidenceとその参照 | 除く。counterexample・completion_pair・separating_pairはCounterexample型としてcounterexamplesへ、completion_fibersはevidenceへ保持する。`rational_polyhedron` は `SolutionSet.representation.certificate` または欠測下で不存在を示す `constructible` の operands から到達する Evidence として保持する |
| Law成立だけのclaim/proposition | 回答のstatusへ反映し、重複する参照を除く |
| 回答のevaluation | applicabilityと、存在すればoutputs.environmentへ射影する |
| Evaluation値 | EvaluationResult型でapplicability・bindings・value・environmentを保持する |
| LawInstance値 | name・role・bindings・parametersを保持する |
| Issueの導出依存 | dependenciesを空にし、details内の導出参照を除く。元のmissing位置と具体的な理由は保持する |

到達しないnodeを除き、同じ型・値・環・基底・関係を持つ表示だけを共有する。
Expression は元式の位置、束縛、parameter、条件、理由を含む保存内容と核の結果型が一致する場合に共有する。
同じ観測要件で複数の dependents が共有後に同じ参照を指すときは、先頭の参照を残す。
量化域と量化子の多重度は Scope に保存する。設計を固定した組立て・移行で担当・共有・対応 View の
量化域を列挙できたときは、組立てが反証された場合も `domain.node` から実際の要素を辿れる。
有限修復の `apply` が反証されたときは、失敗条件の命題が Assignment と SolutionSet を取り、
候補域の不一致を `apply_same_candidate_domain`、同じ候補域内での非所属を
`apply_assignment_in_solution_set` で区別する。
保存用node IDはこの値グラフの参照であり、内部導出の番号と一致することを要求しない。
数学的な値・型・全解・条件・反例の検査と、後続要求が消費する型付き結果は射影前に保持する。
通常の短い回答表示は[実行 §5](execution.md#5-ファイル操作と出力)に従う。

Vocabulary と VocabularyBinding は [Atom 定義](definitions.md#1-ファイルと識別)の schema を使う。
QuestionKindとFieldは[問い](execution.md#3-問い)のkindと出力fieldに限定する。
`outputs`は固定field名をkeyとするobjectであり、任意のkeyを追加しない。
Request.argumentsは`bind.`へ展開した名前順。短形で明記した束縛もorigin=explicitとする。
mapのkind=configuration、diagnoseのdegree=1とside=equation、RepairProblem を読む solve の
mode=solutions は、省略時も引数へ入れ、
origin=defaultedとする。明記した同じ値はexplicitとし、textには元の要求全体を保持する。
pathのStringはrecord欄、Natは位置を表す。
CLIのEnumは問いごとの列挙に限定し、一般のString値として評価しない。
candidate のindexは ordinal selectorとし、JSON数値に変換せずDecimalNat文字列で保存する。
原始parameterの値として束縛する選択肢ではない。
defaultsはCLIのSelectorで表さない省略の意味を、次の閉じた規則で保持する。

| rule | 記録する場合と意味 |
| --- | --- |
| observed_environment | evaluate/checkでonを省略。現在の原始観測環境を読む |
| required_laws | localizeでlawを省略。同じreadingの全required Lawを全parameterの適用域で読む |
| identity_change | localizeでusingを省略。Unit parameterと現在値だけの候補を使う |
| no_law_check | quotientでlawを省略。viewによる商を作り、Law評価の十分性は問わない |
| universal_parameters | check/solve/repair/prepare、law指定のlocalize/quotientでLaw parameterを未束縛にした。declarationはそのLawの完全名、parametersは未束縛parameter名を宣言順に並べ、その型・依存族で全称化する |

map の to_reading 省略時は reading と同じ選択を arguments に origin=defaulted で保持する。
同じruleを重複させず、universal_parametersはparametersが非空のときだけ記録する。
defaultsはruleの辞書順。required_lawsの実際のLaw instanceと量化域は生成したLocalSystem/Scopeへ残す。
これらの既定は要求idとtextに結び付き、CLIへ新しい値や引数名を追加する規則ではない。
静的検査を依頼する command=check は declarations/vocabularies を必須とし、
command=run は両欄を持たない。run の型・宣言は同梱の入力と semantics から再検査する。
全宣言の references、expressions、supplied、依存一覧を run の回答へ複製しない。
以下の宣言 metadata の規則は check に適用する。
declarations は完全名順、vocabularies は manifest.namespace 順。parametersとfieldsは宣言順を保持する。
宣言metadataのTypeは下記のLawの結果型Tに限る。依存参照Ownedは宣言metadataだけで保持する。
dataのconstructorは完全名のDeclarationInfo（kind=data、parametersに引数型）にも列挙する。
名前のないconstructor引数名は`arg0`からの位置名とする。
全 Atom 定義と Law 全体の静的検査が完了した場合だけdeclarations/vocabulariesを全件返す。
指定された全入力の検査が不正・非対応・中断で終わった場合は、この結果ファイルを生成しない。
保存するcheckの結果はrequests/answers/nodesが空。checkでAを省略した場合、inputsにAの欄を作らない。
inputs.path は出力 directory からの固定相対 path で、読めた入力だけに付ける。
InputIdentity.id は Law=`law`、ArchMap=`archmap`、定義ファイルは CLI の指定順に
`definition0`、`definition1`、…とする。定義コピーの path は `inputs/definitions/0.json` 等。
inputs は id の辞書順、Location.input はその id を参照する。元の絶対 path を識別に使わない。
vocabularies.location は定義内の該当 Vocabulary の JSON Pointer を指す。
reading の DeclarationInfo.vocabularies は直接 import した binding を namespace 順に保持し、
他の宣言では空配列とする。reading 名と namespace は独立して識別する。
未使用の語彙・dependency・宣言も vocabularies/declarations に保持し、未使用の理由で issues を生成しない。
原始宣言の DeclarationInfo は定義の名前・型・依存と実入力位置を保持し、
meaning は manifest から読み戻す。原始宣言を Law の宣言位置へ付け替えない。

型付きの解決済み IR は、原始定義表（意味・binding・依存・入力位置）、Law 表（原式・型・
束縛・名前参照・各出現）、ArchMap 表（事実・欠測 slot・由来）を別々に保持する。
同じ定義を複数 reading が参照しても原始型の identity は共有する。後続計算はこれらの表を
直接使う。result.json は検査結果の表示であり、IR 再入力用の別ファイルは設けない。

resolution.referencesは、宣言の署名・式・alignで使った型、宣言、field、constructorの名前を、
元の出現位置と解決先の完全名で保持する。readingの項目では同梱 reading に対する use の参照先を保持し、内側の宣言は
各DeclarationInfoで扱う。束縛変数・組込み型・固定演算はこの名前対応へ加えない。
Law の短名や alias は元の名前の出現全体、field 射影は field 名の token を location とする。
Atom 定義の型・alignment 参照は、元の QName 文字列の JSON Pointer を location とする。
expressionsは明記されたguard、view/law/changeのbody、localの各read、relationの左右を、
元の位置と解決した型で保持する。元の式をinputs/law.lawから読み、宣言署名と名前対応で解釈できる。
再帰viewの有限展開や一般の式のinlineを要求せず、同じ値になる出現も残す。
Law の references/expressions は span 開始順、Atom 定義の references は JSON Pointer の辞書順、
supplied は rule 順に並べる。必要な項目がない配列は空とする。
dependenciesはresolution.referencesの解決先の完全名を重複なく辞書順に並べる。
dataの項目はconstructor引数の型の参照を持ち、各constructorの項目はそのうち自分の宣言部分にある参照を持つ。

DeclarationRuleはsemanticsに属する閉じた規則である。guard_trueはlaw/local/change/relationの
guard省略時にだけ生成し、trueを補う。same_name_alignmentは Atom 定義の correspondence に対して、
同じ型間の同名field対応をpairsへ完全名のsource,target順で並べる。明記したalignは含めない。
local_declared/local_supportはreadingごとにどちらか一つを持ち、local宣言があれば前者、
なければ後者とする。意味は[読取りの圏とcover](computations.md#3-読取りの圏と-cover)に従う。
実際の対象に束縛したcontextやcoverを静的なresolutionへ追加しない。
これらは解決結果の説明であり、Vocabularyの明記された宣言・alignmentsを変更しない。
解決説明を別のLawへ書き出して再入力したときの同じbindingを保証する形式でもない。

Law の Location は元 byte 列の半開区間 span を必須とする。Atom 定義と ArchMap は JSON Pointer を必須とし、
構文エラーでPointerが決まらない場合だけpointer=""とspanを使う。
span を持つ Location は、receipt と result.json のどちらでも開始位置の line と column を必須とする。
いずれも1始まりで、line は元入力の LF で区切り、column は行頭からの Unicode scalar 数に1を足す。
CRLF は LF で次行へ進み、tab も1 scalar として数える。既存の UTF-8 byte 単位の span は保持する。
UTF-8 不正時は不正 byte の直前までの有効な文字列から開始位置を計算する。
span がなく JSON Pointer だけを持つ Location に行・列を補わない。
DeclarationRule.location は、その規則を適用した元の宣言を指す。
Law は宣言全体の span、Atom 定義は該当宣言 object の JSON Pointer とする。
省略されたguardや生成した対応に架空の入力位置を与えず、補完の出所を規則名で区別する。
constructorのDeclarationInfo.locationは定義の該当 constructor object、readingはそのreading全体を指す。
FactPointerのfieldなしはsubject存在、fieldあり・atomなしは未観測slot。
ノードごとの支持集合は出力しない。反例は回答またはjudgmentのcounterexamplesから辿る。
counterexample では bindings と facts から subject・field・入力 Atom を特定し、origin/source へ戻る。
他の証拠も下記の型付き参照と元の式・入力コピーを使って検査する。
欠測は Issue.missing と needed の requirements から元の未観測 slot を辿る。
値と条件の内部検査はrule.location、型付きarguments、conditions、evidenceと開始時の三入力を使う。
この導出DAGは核に保持する。保存値は型付き参照・条件・反例・元入力のコピーから読み、
必要な再検査は同じ定義・Law・ArchMapと問いを再入力して行う。

保存形式は archsig.result/4。result/2・result/3の再利用候補は版不一致として警告し、現在の三入力から
再計算する。semantics は archsig/0.6.0 のままであり、問いや Law の意味は変更しない。

runの再利用候補は現在入力から再計算した結果と照合する。runは`reuse`欄を出力せず、
拒否した候補だけを`warnings`へ記録する。各警告はIssueのusage形式で、
`details.argument="--reuse"`と拒否理由のmessageを持つ。警告がなければ`warnings`も省略する。
通常の標準出力と保存したresult.jsonで同じ規則を使い、警告だけでは状態・終了コードを変えない。
checkの`reuse`は`requested=false`、両件数0、`rejected=[]`の固定metadataである。
再検査と決定性の条件は[実行 §7](execution.md#7-版正規化再利用)に従う。

### 保存結果から検査範囲を読む

`check` は `declarations` に型検査済みの宣言を列挙する。
`run` で何を検査したかは `requests` と `answers` を同じ `id` で結び、
問いの選択、実引数、量化域、判定を一緒に読む。

| 表示する情報 | 保存結果で読む欄 |
| --- | --- |
| 問いと選択した宣言 | `requests[].text` と `head`。元の入力で宣言の意味を確認する |
| 束縛と省略規則 | `requests[].arguments` と `defaults`。subject selector から snapshot と個体を読む。answer selector は元の Answer と path を示し、保存先のある出力は `outputs` の参照から型と値を辿る |
| 評価結果に残る束縛 | 保存結果から `EvaluationResult` に到達した場合は `value.bindings` を読む。例えば `completion_pair` の `first_result` と `second_result` が指す評価は、各補完の場合に分けて読む |
| 検査対象と量化域 | `answers[].scope` の `readings`、`snapshots`、`modes`、`domain` と `quantifiers`。量化子の `domain.node` で `kind=finite` の Domain を辿れる場合、`elements` の件数を表示する |
| 成立・反証・未決 | `answers[].status` と、適用可否がある場合は `applicability`。未決は `reasons` の理由と `missing`、反証は `counterexamples` の参照を辿る |

次を `read-scope.jq` として保存し、`jq -f read-scope.jq RUN_DIR/result.json` を実行すると、
出力先 `RUN_DIR` の結果を問いごとの表示用 JSON として読める。量化域の件数が取得できない場合は `null`、有限空域は `0` と表示する。
量化子の順序と多重度は保存値どおりに残す。出力の参照は ID・型・状態を表示し、参照値の個体はその値も表示する。
全 Map 行や反例の内容は、表示した参照で元の `nodes` から読む。

answer selector の path は問いで指定した経路を保持する。`outputs.evaluation` は保存射影で除かれる。
`evaluate` が `outputs.value` を保存した場合、`$t.evaluation.value` はその欄へ対応する。
同様に、`$t.evaluation.environment` の環境が保存される場合は `t.outputs.environment` に対応する。
`check` の評価値は、後続の問いが選択できる場合でも、保存結果で対応する出力欄がないことがある。
`needed($t)` の空の path は回答全体を指す。
下の例では、問いの head と arguments の両方について、単一の出力欄と上記の保存先を展開する。
`saved_node: null` は、この表示で参照を展開しなかった場合に付く。
例えば `$m.candidate.source` の始域は、元の保存結果で `outputs.candidate` の node の
`value.source` を辿って確認する。他の経路は[公開する意味上の射影](#公開する意味上の射影)に従う。
確認に必要な値が保存されていない場合は、同梱入力と同じ問いで再検査する。

```jq
def describe($nodes):
  if .node? then
    $nodes[.node] | {id, type, state} + (
      if (.type | if type == "array" then .[0] else null end) == "Ref"
      then {value} else {} end
    )
  else null end;

def describe_selector($requests; $answers; $nodes):
  if .kind == "answer" then
    . as $selector
    | $answers[$selector.id].outputs as $outputs
    | . + {saved_node: (
        if $selector.path == ["evaluation", "value"]
           and $requests[$selector.id].kind == "evaluate" then $outputs.value
        elif $selector.path == ["evaluation", "environment"]
        then $outputs.environment
        elif ($selector.path | length) == 1 then $outputs[$selector.path[0]]
        else null end
        | describe($nodes)
      )}
  else . end;

INDEX(.nodes[]; .id) as $node
| INDEX(.requests[]; .id) as $request
| INDEX(.answers[]; .id) as $answer
| .answers[]
| $request[.id] as $ask
| {
    id, status, applicability, text: $ask.text,
    head: ($ask.head | describe_selector($request; $answer; $node)),
    arguments: [
      $ask.arguments[]? | .value |= describe_selector($request; $answer; $node)
    ],
    defaults: $ask.defaults,
    readings: .scope.readings, snapshots: .scope.snapshots,
    modes: .scope.modes, domain: .scope.domain,
    quantifiers: [
      .scope.quantifiers[]?
      | ($node[.domain.node // ""] | .value) as $d
      | . + {finite_members: (
          if $d.kind == "finite" and ($d.elements | type) == "array"
          then ($d.elements | length) else null end
        )}
    ],
    outputs: (.outputs | with_entries(.value |= describe($node))),
    reasons: [.reasons[]? | {code, message, missing}],
    counterexamples: (.counterexamples // [])
  }
```

| 入力と問い | 表示と読み方 |
| --- | --- |
| R2 の P3 縮約の入力 `check` と消費処理の9問 | `check` の `declarations` に `P3Main.Carry` がある。9件の `requests` は消費処理の view・Law と `needed` を選び、9件が成立。Carry と global Map は今回の9問では未束縛で、操作保存は検査対象外 |
| Map を選んだ評価 | `t=evaluate(R.table,bind.s=@v/s)` の Map 値を `bound=evaluate(R.lookup,bind.f=$t.value,bind.x=@v/row-000)` が消費する。selector を `t.outputs.value` から型付き Map へ辿り、`bound` の成立と lookup の像 `@v/row-001` を表示する |
| R2 の `beforeSource` 欠測例 | `probe` は `case01/consume_chunk` を束縛し、`undetermined` と `missing_observation` を返す。`P3Main.Effect.beforeSource` が必要な slot。後続の `needed` の成立は観測計画を得たことを表す |
| `empty=check(R.empty)`。元式は `forall q in set<Bool>{}. q` | `established`、`q` の有限域は0件。型の検査と、空域での全称条件の成立を分けて表示する |

この表示で読める具体的な対象は、保存された selector、Scope、値と参照の範囲で確認できる。
ノードごとの内部支持を要する確認には、同梱の三入力と同じ問いで核の再検査を行う。

## 2. 回答、条件、導出

各選択問いにちょうど一件のAnswerを返す。値を返す問いは必要な出力が構成できればestablished。
命題を問う問いはclaimをPropositionへ向け、そのjudgmentとAnswer.statusを一致させる。
evaluateがBool=falseを返す場合も値の評価はestablishedである。
build/map/compose/localize/repairのclaimは選択した構成条件、solveは修復の存在、
quotientのlaw指定時は評価族の保存、compareは選択した比較の成立を表す。
repairの構成条件は、許された候補域の全解における[元Assignmentの一意性](computations.md#修復の一意性)、
その割当てと更新後の具体値の確定、元の更新・Lawへの再検査を含む。
全解集合の非空性は別のinhabited命題として、repairのoutputs.existenceに保持する。
この命題はsolveのclaimと同じ意味を持ち、repairの構成条件を表すoutputs.propositionとは区別する。
存在の証拠を独立に検査済みで、一意性・具体値・再検査が未完了なら、existenceを残しrepairのclaimは未決、
Repair/objectは未生成とする。全補完で一意でも値が補完に依存する場合もこれに含む。
解が空ならinhabitedとunique_solutionを反証し、repairの構成条件もrefutedとする。
原始対象が欠測で未完成でも、既知の有理制約が全候補を反証する場合は、
`constructible` 命題で不存在を示す。operands は Text(`rational_solution`)、原始 root、元 parameter の Domain、
空集合を示す Evidence、元の順序の change 対象、LawInstance の順に並ぶ。
solve はその命題を proposition に、repair は existence に出す。Scope は全補完を含む。
repair の proposition は Text(`repair`) と existence を operands に持つ。
異なる二つの解Assignmentがあればunique_solutionと構成条件をrefuted、理由をcondition_failedとする。
この場合はinhabitedの成立と全解集合を保持し、Repair/objectを生成しない。
どちらの反証も修復構成の不成立だが、非一意を修復不存在と読み替えない。
diagnoseのclaimはfiniteのdegree=1では大域解の存在、affineのdegree=1では対象障害類の零性とする。
finiteのdegree=0はmatching familyと大域制限の全体を返す値の問いで、claimを持たない。
affineのdegree≠1はspaceの計算を問いとし、class/claimを作らず、spaceが得られればestablished。
degree=1でspaceだけを計算でき対象classが構成できなければundeterminedとし、classを零としない。

反証ではclaimと検査可能な反例を必須とする。不存在の反証には全候補を尽くす証拠が要る。
構成できたdomainや式、確定済みの値・反例を、別の出力が未決でもoutputs/nodesへ保持する。
反証された構成のmapやrepairは出力しない。未着手もundeterminedと停止理由を返す。
mapのkind=object_algebraだけが反証された場合、別途確認済みのconfiguration_mapを持つOperationは保持できる。
buildのObjectAlgebraが未決・反証でも、既に構成したArchitectureをobjectとして保持する。
unknown、局所可視性不足、非対応の結果を通常の値として後続計算へ流さない。
`needed`は元の問いが未決でも理由を読める。元の障害を返す計画自体はestablishedになり得る。

Lawの結果型TとNode.typeに使うTypeは次の再帰文法に従う。

```text
T = P | ["Path",QName,QName] | ["List",T] | ["Tuple",T,T,...]
      | ["Set",T] | ["Option",T]
Type = T | DerivedType | ["Vector",Ref] | ["ModuleMap",Ref,Ref]
         | ["List",Type] | ["Tuple",Type,Type,...] | ["Set",Type] | ["Option",Type]
```

DerivedTypeは後述の表の導出型名からPath/Vector/ModuleMapを除いたString、およびEvidence。
Tは原始型Pを拡張した結果型であり、PathやそのcontainerをArchMapの原始型へ追加しない。
TにはLawの型適格性も適用する。例えばSetの要素にPathを置く型は形成しない。
Path/Vector/ModuleMapは必ずこのarray型を使い、型名だけのStringを使わない。
表の短い型名はこの型の略記。PathのQNameは始域・終域のentity型。
VectorのRefはModule、ModuleMapの二つのRefは始域・終域のModule。
同じ座標や同型な型でも、このidentityを暗黙に同一視しない。
ownerのidentityは標準構成が指定する意味対象の同一性であり、表示nodeの番号の一致ではない。
同じ生成対象を共有した場合と重複して表示した場合は、元の根・宣言・束縛・構成を照合して
同じownerとして型検査する。別の生成対象を、群の同型やpayloadの一致だけで統合しない。
Pに属する型のpayloadは[原始encoding](inputs.md)に従う。
Pに属さないList/Tuple/Setのpayloadは、成分ごとにそのTypeの既出nodeを指すRefのarrayとする。
Pに属さないOptionのpayloadは`{"none":true}`または`{"some":Ref}`で、someの参照先は要素Typeと一致する。
この規則を入れ子のcontainerにも再帰的に適用する。本文の表内の型名はその型のRefを意味する。
型が外側から分からない値は`TypedValue={type:Type,value:Payload}`とする。

Proposition以外のNodeにjudgmentを置かない。Propositionのvalueは命題の式、judgmentはその判断。
未知でも式を構成できるPropositionはstate=valueを持てる。
state=blockedはvalueを持たず、reasonsが一件以上。partialは位置・分岐を失わない表示専用である。
valueにはblocked nodeを含めない。ただし構成条件・式・未決理由の参照は保持できる。
第6節のcompletion_fibers.data.solutionsだけは、証明対象を識別するためにblockedな
SolutionSetを参照できる。そのvalue・partialの消費や公開射影は許さず、他の欄へこの例外を広げない。

全Refを導出DAGの辺とし、nodesは既出nodeだけを参照する順に並べる。
idは`n0`から連続する10進番号。同じ実行内で一意であり、番号に数学的意味を付けない。
このDAGは結果を正当化する依存関係を示す。物理的な計算計画や実行traceを表すものではなく、
node数・並び・共有から実行順やキャッシュ動作を推測する保証を置かない。
Construction、条件、証拠から、生成した構造と適用条件・正確な計算を確認できるようにする。
argumentsは構成の入力、conditionsは入力から構成を許すProposition、evidenceは結果専用の証拠。
成立未確認の条件を必要とする値をstate=valueとして確定させない。
全leafは現在の Atom 定義の宣言、Aの原始位置、Lの式、または本仕様の固定構成規則へ達する。
CLIのselectorはこれらを選ぶためだけに使い、新しい原始leafにしない。
Scopeは実際の根・量化域・仮定を全件保持する。全補完を含む場合domain=all_completionsとし、
候補parameter等の量化もquantifiersに残す。仮定の追加はLawの式から生成したPropositionだけとし、
同じnodeのconditionsに検査結果を残す。

### 公開する意味上の射影

`$id.output`は出力全体を、その型の数学的な結果として参照する。
結果専用recordからの射影は、semanticsで固定した次の閉じた表だけを許可する。
表の型は射影先nodeのTypeであり、依存するModule、CandidateSpace、subjectのidentityを保持する。
variantや引数から型が静的に確定しないときは、構成した値の型を照合してから束縛する。

| 元の型 | 許可する欄またはpathと、結果の型 |
| --- | --- |
| Architecture | root: 元の根entity参照型 |
| Evaluation | value: 評価式の結果型、environment: Architecture |
| Repair | domain: CandidateSpace、solutions: SolutionSet、parameters: Assignment、object: Architecture |
| RepairProblem | domain:CandidateSpace、internal:Domain、units:Domain |
| ChangeRange | problem:RepairProblem、enabled:Domain |
| List<ChangeRange> | [index]: その位置のChangeRange（完全なscopes.rangesだけ） |
| Selection | domain:CandidateSpace、solutions:SolutionSet、parameters:Assignment、object:Architecture |
| RepairObservation | problem:RepairProblem、range:ChangeRange |
| Assignment | domain: CandidateSpace |
| CandidateSpace | base: Architecture、parameters: Domain、states: StateSpace、action: StateMap |
| SolutionSet | domain: CandidateSpace |
| EquationSpace | base: Architecture、parameters: Domain |
| EquationSolutionSet | domain: EquationSpace |
| LocalSystem | base: Architecture、cover: Cover、topology: Topology |
| Diagnostic | system: LocalSystem。affine_cechではspace: Cohomology、class: Class。finite_matchingではmatching: Domain、global: SolutionSetまたはEquationSolutionSet、restriction: StateMap |
| Cohomology | module: Module |
| Class | cohomology: Cohomology、coordinates: 当該cohomology.module上のVector |
| Vector | module: そのVectorのownerであるModule |
| Module | ring: Ring、free_rank: Z、torsion: List<Z> |
| ModuleMap | source: Module、target: Module |
| StateMap | source: Domain、target: Domain |
| Quotient | domain: CandidateSpaceまたはSolutionSet、classes: Domain、projection: StateMap、descent: StateMap、fiber: Domain（指定値がある有理多面体） |
| Operation | source: Architecture、target: Architecture、candidate: MapCandidate、configuration_map: ConfigurationMap、action: AtomMap、word[index]: その位置の原始arrow/correspondence参照型 |
| Path | source/target: 各端点の参照型、generators[index]: その位置の原始arrow/correspondence参照型 |
| MapCandidate | subject: 元arrow/correspondence参照型、source: Architecture、target: Architecture、action: AtomMap |
| ConfigurationMap | candidate: MapCandidate |
| ObjectAlgebra | base: ObjectComponent |
| ObjectComponent | object: Architecture、subject: 元entity参照型 |
| ObjectAlgebraMap | source: ObjectAlgebra、target: ObjectAlgebra、configuration_map: ConfigurationMap |
| Comparison | diagnosticsの場合だけcohomology_map: ModuleMap、kernel/cokernel: Module、class_transport: Proposition、finite_map: StateMap |

free_rankはJSONのNatを同じ非負整数の原始Z encodingへ、torsionは正の整数文字列の列を
原始List<Z> encodingへ変換する。これらは意味上の整数不変量を読む固定の射影規則であり、
他のmetadataのStringやNatへ暗黙の型変換を広げない。
word/generatorsは順序に意味を持つ列である。この二pathはindexまでを一つの射影とし、
異種の参照を含む列全体をList型へ変換しない。取り出した参照の型と始終点は元の宣言に従う。

Lawの結果型Tでは、List/Tupleの[index]、dataの現在のconstructor引数の[index]、
Optionのsomeを許可し、その後の成分にも型に従って同じ規則を適用する。
Refのencoding内のsnapshot/subject文字列、Termの構文表示等は構造射影の対象に含めない。
Set/Mapと意味上の集合表はindexで選べない。Assignment.entriesもsubjectを添字とする集合表であり、
entries[index]から元parameter値を取り出す経路を設けない。
完全なscopes.rangesのList<ChangeRange>は、上表の専用規則で[index]を許す。
範囲外はprojectionのcondition_failed、未生成・partialならdependency_blockedとし、
暫定一覧を型付きの完全な値として扱わない。他の導出型containerへ一般化しない。

各段階をこの表またはTの構造射影で型付けできることを要求し、表外の中間欄を経由しない。
結果が匿名recordのまま終わるpathも許可しない。SolutionSet.representation、
Class.representative、Diagnostic.local_sections、Vector.coordinates、Moduleの生成元・関係、
ModuleMap.columns、証拠の内部欄は表示・検査用としてJSONに保持し、CLIによる射影はusageとする。
Class.coordinatesは商加群の元を表すVector全体であり、その座標列を原始値へ取り出す規則を含まない。
Čech複体のordered/increasing表示の選択に関わるcomplex、cycles、boundaries等も表に含めない。
核はこれらの表示や証拠から、公開された数学的な値と条件が正しく導かれることを検査する。

最終値が既出Refなら、そのnodeをそのまま後続の束縛へ使う。Module等のownerを複製せず、
既存nodeのargumentsやScopeを書き換えない。元の出力からの選択はRequest.Selector.pathに保持する。
inlineの原始値・Tの成分、上記の整数encoding変換では、その型と値を持つprojection nodeを生成し、
argumentsを元の型付き出力node一つ、rule.pathをその出力からの全射影列とする。
rule.pathには出力field名を含めない。Scopeと原始支持は元の出力から引き継ぐ。
constructionのrule.pathはname=projectionの場合だけ非空の列を必須とし、他の構成では省略する。
核はSelector.path、公開規則、実際の値と型を照合し、projection nodeではrule.pathから抽出を再検査する。
この規則は、式のtuple成分を表すExpressionのprojectと区別する。
新しいnodeのargumentsは既出の元出力だけを指し、value内のRefも既出nodeに限る。
既出childから後の親recordへの逆向きの辺を追加しない。

Constructionは次の閉じた列挙とする。各規則の意味は[核の構成](computations.md)に従う。
`binding, projection, expression, evaluation, law_instance, configuration,
architecture, model_assembly, model_map_assembly, atom_universe, atom_map, map_candidate, configuration_map, object_component,
object_algebra, equation_family, equation_map, circuit_pattern, circuit_case, circuit_detector,
circuit_map, invariant, invariant_map, signature_axis, signature_map, value_map, value_equivalence,
declaration_transport, object_algebra_map, operation, composition,
comparison, domain, state_space, state_map, candidate_space, solution_set, equation_space, equation_solutions, path, context, context_map,
cover, topology, local_system, equation_presentation, ring, polynomial, finite_function, ring_map, ideal, module, module_map, vector, action,
complex, cochain_map, cohomology, class, diagnostic, assignment, repair, repair_problem, change_range, selection, repair_observation, quotient, observation_plan,
proposition, evidence`。作者が呼ぶ関数名として公開しない。

## 3. 対象・式・写像

`Binding={name:String,value:Ref}`、`Slot={subject:Ref,field:QName}`とする。
Expressionは原式または核の固定変換を表し、自由parameterとbindingsを明示する。
`multiply` は同じ数値型 `Z` または `Q` の二つのoperandの積を表し、結果も同じ型を持つ。
数値引数を持つ多項式の係数にも使い、観測変数の冪と引数への依存を保持する。
保存結果の再利用は現在の三入力から構成を再検査する。`multiply` を含まない既存のExpressionも同じ形式で読み取る。

| Type | Payload |
| --- | --- |
| Expression | `{kind:"source",location:Location,parameters:Parameter[],bindings:Binding[]}` / `{kind:"transform",operation:"difference"\|"multiply"\|"substitute"\|"compose"\|"project"\|"equal"\|"not"\|"and",operands:Ref[],parameters:Parameter[],bindings:Binding[],position?:Nat}` / `{kind:"change_update",source:Expression,field:QName,parameters:Parameter[],bindings:Binding[]}` / `{kind:"object_reading",object:ObjectComponent,declaration:QName,parameters:Parameter[],bindings:Binding[],returns:T}` |
| Evaluation | `{expression:Expression,bindings:Binding[],environment?:Architecture,parts:{location:Location,value?:Ref,residual?:Ref,children:Ref[]}[],value?:Ref,applicability:"applicable"\|"not_applicable"\|"undetermined"}` |
| LawInstance | `{name:QName,role:Role,bindings:Binding[],guard?:Expression,body:Expression,occurrence:Location}` |
| Proposition | `{predicate:Predicate,operands:Ref[],quantifiers:Quantifier[]}` |
| Configuration | `{family:FactPointer[],requirements:FactPointer[],relations:[FactPointer,FactPointer][],identifications:[FactPointer,FactPointer][]}` |
| Architecture | `{reading:QName,root:Ref,configuration:Configuration,laws:LawInstance[],internal_arrows:Ref[],overrides:{slot:Slot,value:Ref}[],state_of?:Architecture}` |
| ModelAssembly | `{reading:QName,fragments:Ref,interfaces:Ref,design?:Architecture,object:Architecture,algebra:ObjectAlgebra,inclusions:{fragment:Architecture,applied?:Architecture,map:ConfigurationMap,restriction:ConfigurationMap,generators:{source:Operation,target:Operation,proposition:Proposition}[]}[]}` |
| ModelMapAssembly | `{source:Architecture,target:Architecture,source_assembly:ModelAssembly,target_assembly:ModelAssembly,correspondences:Ref,configuration_map:ConfigurationMap,locals:{correspondence:Ref,source:Architecture,target:Architecture,map:ConfigurationMap,restriction:ConfigurationMap,proposition:Proposition}[],generators:{source:Operation,target:Operation,proposition:Proposition}[],laws:{source_object:ObjectComponent,target_object:ObjectComponent,source_law:LawInstance,target_law:LawInstance,proposition:Proposition,parameter_domains?:{position:Nat,source:Value[],target:Value[],images:Value[]}[]}[]}` |
| AtomUniverse | `{atoms:FactPointer[]}` |
| AtomMap | `{universe:AtomUniverse,images:FactPointer[]}` |
| MapCandidate | `{declaration?:QName,subject?:Ref,source:Architecture,target:Architecture,action:AtomMap}` |
| ConfigurationMap | `{candidate:MapCandidate}` |
| Operation | `{source:Architecture,target:Architecture,candidate:MapCandidate,configuration_map:ConfigurationMap,action:AtomMap,name:OperationName,word:Ref[]}` |
| Path | `{reading:QName,source:Ref,target:Ref,generators:Ref[]}` |

修復済みの全体から作る owned component の Architecture は `state_of` を通じて元対象の
更新値を共有する。部分対象の所属域と Law の適用は、その component に対して確認する。

ModelAssembly の fragments と interfaces は、元 View・束縛から評価した型付き値を指す。
`design` は両 View の評価に使った実 `apply` の出力を指す。
設計選択付きの組立てとその移行は、選択した構成を回答の範囲とする。構成上の代数の
割当てと代数の量化域は各導出に属する。回答の Scope は実際に読んだ担当・共有・対応 View の
量化出現を保持し、後段の構成が未決の場合も、確定した有限域を辿れる。
`local.<parameter>` を選んだ担当は `inclusions[].applied` がその `apply` の出力を直接参照する。
`fragment` は同じ更新値を保ち、組立てと共通の U で包含・再制限を検査するための局所対象である。
各 inclusion.map は同じ全体 object を終域とし、generators は局所の各生成操作の像と全 U 上の
自然性を確認した命題を持つ。この有限表示を語へ延長する。局所にある全称 Law と、対象域の増えた
全体の Law の成立はそれぞれ元の式で検査し、包含の構造保存から成立を推論しない。
restriction はその局所像への再制限と逆対応を検査した
実写像を持つ。元の担当別の原始位置と共有の対応を、代表個体へ潰して保存から消さない。
保存後は現在の三入力・元 Request から構成を再検査し、保存済みの成立表示だけで受理しない。

ModelMapAssemblyは局所correspondenceの元View・束縛、始終の組立て結果と全体写像を保持する。
locals.mapは元の担当間の写像、locals.restrictionは始終の局所像間で全体写像を制限した実写像であり、
propositionは包含と再制限の可換性を確認する。generatorsは全体の生成元保存、lawsは各対象・元Law出現の
適用/required status/Bool読取りの移送を確認する。局所行やLaw出現を、同じ値だけを理由に統合しない。
各有限 parameter の値輸送には全単射を要求する。修復状態で有限族を比較した成立行には `parameter_domains` が付く。
各行は元 Law の宣言順での `position`（0 始まり）、始終の全域値 `source` / `target`、
および `source` の各値に対応する輸送後の値 `images` を持つ。
適用・Bool 読取りの反証では、`bindings` が始域の実代入、`left` / `right` が各選択状態での実 Bool 値を指す。
全単射の失敗は `parameter_transport` に型・全域・各像と、最初の失敗の添字を保存する。
修復状態上の Law の反証は、保存結果の `law_transport.source` / `target` から、始終それぞれの
`ModelAssembly`、比較した `ObjectComponent` と元の `LawInstance` を参照できる。
対応する終域出現が見つからない場合は `target` を省略する。理由の `location` は始域 Law の宣言位置を指す。
`facts` には反証点で実際に読んだ原始観測 Atom を含める。修復で設定した値は組立て側の参照から辿る。
ConfigurationMapの確認済み結果は、操作/Lawの移送が反証・未決でもconfiguration_mapとして保持できる。
map:ModelMapAssemblyは全構成条件が成立した場合だけ返す。始終の対象自身のLaw真偽と写像の保存命題を区別する。
ConfigurationMap同士のcomposeは同じMapCandidate/AtomMap表現を返し、comparison.kind=actionは全Uの像を比較する。

AtomUniverse.atomsは全入力snapshotのsubject存在事実と全既知field Atomを、FactPointerのcanonical順で
一度ずつ含む。未観測slotをAtomに加えない。同じrunの全AtomMapは同じuniverseを使う。
imagesの長さはatomsの長さと等しく、各位置は対応するAtomの像で、全像は同じuniverseに属する。
correspondenceの作用はsourceの全family上をMap/alignで写し、その外をtarget rootの存在Atomへ送る。
内部arrowはsource部分family上を[標準規則](computations.md#1-対象作用law-instance)で写し、その外を固定する。
空語は全universeの恒等、合成はこの総写像の通常の合成であり、family外の像を置き直さない。

OperationNameは`{kind:"generator",subject:Ref}`、`{kind:"identity",object:Ref}`、
`{kind:"word",generators:Ref[]}`。wordは原始correspondence参照の順序列。
内部生成操作のwordは原始arrow参照の順序列とし、両階層を混在させない。
合成はgeneratorsに元のOperationを参照し、自分自身を参照しない。
Operation.configuration_mapは必須で、同じcandidateの保存条件を確認済みのConfigurationMapを指す。
source/target/actionはそのcandidateの各欄と一致させる。反証または未決の候補はそのままOperationとして扱わない。
Operationの合成は端点を確認したConfigurationMapの合成をconfiguration_mapに持つ。
MapCandidateは原始候補を持つ場合だけdeclaration/subjectを保持する。
この二欄は両方を持つか、両方を省略する。
合成候補では両欄を省略して構成のargumentsに全生成元を残す。恒等では両欄を省略してrootへ依存する。
Architecture.overridesは候補の値であり、元のArchMapを変更しない。
有限parameterのsolve/repairでは、構成に必要な未観測ownerの整合補完が一元なら、
その補完で標準構成を再生成できる。元のConfiguration要求にowner slotを保持し、
FとAtomUniverseは既知の観測Atomだけから作る。確定した所属はownerの観測Atomや
Architecture.overridesに追加しない。この構成のscopeはall_completionsであり、
消費時には現在の三入力・元requestから整合補完とConfiguration・Law instance族・
内部arrowを再生成して照合する。owner以外の欠測を残す構成や、複数のowner補完を
この経路で完成値にしない。後者の存在・一意性判断はcompletion_fibersで保持する。

Path.generatorsは原始arrowまたはcorrespondence参照の順序列。空列はsource=targetの恒等。
それぞれの始終点と作用をLawの宣言から復元する。異なる階層の生成元を一つのPathへ混在させない。
Evaluation.environment省略は原始観測、指定時はそのArchitectureのoverridesを適用した環境を指す。

Expressionのsource型は参照先の型、differenceは同じ数値型二項の差、substituteは第1項へbindingsの
型を保つ同時代入、composeは二項の順序合成、projectはpositionにおけるtuple成分である。
equalは同じ型の二項のLawの等値、notはBool一項の否定、andはBool二項の連言。positionはprojectだけ必須。
change_updateは、sourceが指す元change body全体の文脈で選択されたfieldの更新値を表す。
sourceは同じchangeのbody全体を指すsource型Expressionとし、parameters/bindingsはsourceと一致させる。
fieldは第1参照引数の型の更新可能fieldの完全名で、返り型はそのfieldの型とする。
let束縛、ifの実選択、同時更新前の値、guardと適合条件を元changeから再評価する。
guardが偽なら更新値を作らず、必要な条件・値が未知なら未決を保持する。
分岐間の更新field集合は和集合を取り、選択した枝で更新されないfieldは元の値を保持する。
plain withの右辺Sourceは従来の形式を保つ。
object_readingは標準適用域上の宣言読取りで、viewでは非適用をnone、適用をsome(value)とする
Option返り型、Lawでは適用時の原式成立・非適用時trueを返すBool型を持つ。
parametersは残るscalar等の値parameterで、bindingsの参照を保ってその型の全域を動く。
欠測をnone/trueに置き換えず、その評価をblockedとする。
Evaluation.partsは元ASTの各出現を保持し、子のEvaluationを先に置く。
等号の左右の値、数値成分の残差、量化instanceの束縛を異なる参照として残す。
guard=falseのLawはapplicability=not_applicableとし、全称要求へ違反を追加しない。

有限な未束縛Law parameterのcheckは、元Sourceのparametersに残るparameterを宣言順に持ち、
明示bindingsを固定したLawInstanceをlaw_holdsのoperandとする。各parameterの型Domainと実直積Domainを保持する。
直積の型は一parameterならその型、二parameter以上なら宣言順のTuple型とし、各実rowは全parameterを束縛した
LawInstanceと適用Evaluationを持つ。族全体のEvaluationは元body Sourceをexpressionとし、固定bindingsと、
元body位置の一part（childrenは実rowの適用Evaluation全件、valueは全称集約値）を持つ。
wholeのapplicability=applicableは族全体の要求を表す。個々のguard=false rowはnot_applicableとし、
そのpartsにはguardの実評価と、valueもchildrenもない元body位置を残す。未評価bodyを成立値にしない。
全row非適用の族は全称成立であり、finite_exhaustionのcheckedは非適用rowも含む実直積件数となる。
空直積は成立・checked=0・instances=[]とし、具体rowやbody Evaluationを生成しない。

Predicateは`law_holds, constructible, equal, word_equal, action_equal, relation_equal,
configuration_preserved, object_algebra_preserved, cover_adequate, restrictions_compatible,
sheaf_condition, action_laws, inhabited, solution_member, unique_solution, class_zero, diagnostics_preserved, sufficient, divides,
required_iff, applicability_iff, equation_holds_iff, residual_zero_iff, profile_compatible, circuit_sound,
circuit_matches, implies, circuit_accepts, invariant_transport,
signature_transport, naturality, inverse_maps, declaration_transport`。
law_holdsのoperandsはLawInstance、equal系は比較順の二値、inhabitedはSolutionSet、
inhabitedはEquationSolutionSetも受け取る。class_zeroはClass、diagnostics_preservedはComparison、
sufficientはQuotient、dividesは順にZの除数と被除数。
solution_memberのoperandsは順にSolutionSet、同じCandidateSpace上のAssignmentとし、
その元割当てが候補域のguardと解集合の全要求を満たすことを表す。
unique_solutionのoperandsはSolutionSet一つで、元Assignmentの等値に関して解が
ちょうど一つ存在することを表す。空集合と、異なる二解がある集合では偽である。
EquationSolutionSetの状態解や同効果による商を、この一意性の対象にしない。
repairの構成条件はunique_solutionを条件に持ち、唯一のAssignmentのsolution_memberと、
元の更新・Lawへの再代入を証拠に保持する。具体的な二解で非一意を反証する場合は、
二つのsolution_memberの成立と、同じCandidateSpace上の二つのAssignmentの不等を確認する。
補完ごとに解が変わる場合の一意性判断は §6 の補完表または同次核の証拠で検査し、
補完全体に共通する具体Assignmentを要求しない。
その他は検査する構成のargumentsと同じ順のoperandsを使い、constructibleの第1operandだけは
Construction名を持つText nodeとする。欠測下の有理解の不存在と repair の形式は上記に従う。
これらは結果上の命題表示でありLawの呼出しAPIではない。

### Object algebraの有限表示

| Type | Payload |
| --- | --- |
| ObjectComponent | `{kind:"base"\|"owned",subject:Ref,object:Architecture}` |
| EquationFamily | `{indices:LawInstance[],observable_factors:Ring[],embedding:{universe:AtomUniverse,anchor:FactPointer,coordinates:{instance:LawInstance,component:Nat[],factor:Nat}[]},objects:{object:ObjectComponent,evaluations:Evaluation[],holds:Proposition[],presentations:EquationPresentation[]}[]}` |
| CircuitPattern | `{universe:AtomUniverse,queries:CircuitQuery[]}` |
| CircuitCase | `{object:ObjectComponent,index:LawInstance,component:Nat[],pattern:CircuitPattern,when:Expression,refutation:Evaluation,soundness:Proposition}` |
| CircuitDetector | `{index:LawInstance,component:Nat[],parameters:Parameter[],cases:CircuitCase[]}` |
| Invariant | `{kind:"function",declaration:QName,parameters:Parameter[],bindings:Binding[],returns:T,values:{object:ObjectComponent,expression:Expression,evaluation:Evaluation}[]}` / `{kind:"predicate",instance:LawInstance,parameters:Parameter[],values:{object:ObjectComponent,expression:Expression,evaluation:Evaluation}[]}` |
| SignatureAxis | `{invariant:Invariant,value_type:T,selected:Bool}` |
| ObjectAlgebra | `{universe:AtomUniverse,objects:ObjectComponent[],base:ObjectComponent,extension:{kind:"finite_pattern",profiles:{object:ObjectComponent,pattern:CircuitPattern}[],compatibility:Proposition[]},equations:EquationFamily,circuits:CircuitDetector[],operations:{kind:"typed_free_words",generators:Operation[]},invariants:Invariant[],signature:SignatureAxis[]}` |
| ValueMap | `{source:Domain,target:Domain,source_type:T,target_type:T,subjects:[Ref,Ref][],declarations:[QName,QName][],generators:[Ref,Ref][]}` |
| ValueEquivalence | `{source:Domain,target:Domain,forward:ValueMap,inverse:ValueMap,left_inverse:Proposition,right_inverse:Proposition}` |
| EquationMap | `{source:EquationFamily,target:EquationFamily,indices:{source:LawInstance,target:LawInstance,required:Proposition,holds:{source:ObjectComponent,target:ObjectComponent,applicable:Proposition,equivalent:Proposition}[],components:{source:Nat[],target:Nat[],zeros:{source:ObjectComponent,target:ObjectComponent,equivalent:Proposition}[]}[]}[]}` |
| CircuitMap | `{source:CircuitDetector,target:CircuitDetector,cases:{source_object:ObjectComponent,target_object:ObjectComponent,source:CircuitCase,target:CircuitCase,matching:Proposition,when_implies:Proposition,accepted:Proposition}[]}` |
| InvariantMap | `{kind:"function",source:Invariant,target:Invariant,values:ValueEquivalence,checks:{source:ObjectComponent,target:ObjectComponent,commutes:Proposition}[]}` / `{kind:"predicate",source:Invariant,target:Invariant,checks:{source:ObjectComponent,target:ObjectComponent,equivalent:Proposition}[]}` |
| SignatureMap | `{axes:{source:SignatureAxis,target:SignatureAxis,coordinates:ValueEquivalence,selected:Proposition,checks:{source:ObjectComponent,target:ObjectComponent,commutes:Proposition}[]}[]}` |
| DeclarationTransport | `{kind:"local"\|"change"\|"relation",source:QName,target:QName,parameters:[String,String][],clauses:{source:Expression,target:Expression,arguments:ValueMap,values:ValueMap,commutes:Proposition}[]}` |
| ObjectAlgebraMap | `{source:ObjectAlgebra,target:ObjectAlgebra,configuration_map:ConfigurationMap,declarations:DeclarationPair[],object_maps:{source:ObjectComponent,target:ObjectComponent,map:ConfigurationMap}[],equations:EquationMap,circuits:CircuitMap[],operation_maps:{source:Operation,target:Operation,naturality:Proposition}[],invariants:InvariantMap[],signature:SignatureMap,transports:DeclarationTransport[]}` |

`CircuitQuery={kind:"atom",atom:FactPointer,present:Bool}`または
`{kind:"relation"|"identification",left:FactPointer,right:FactPointer,present:Bool}`。
`DeclarationPair={source:QName,target:QName,parameters:[String,String][],fields:[QName,QName][]}`。
parametersは宣言順の引数名対応、fieldsは実際のalign/同名対応とし、型は入力の検査済み宣言から得る。
source/target は [宣言対応の規則](computations.md#1-対象作用law-instance)で選んだ完全名を保持する。
reading の prefix が違っても短名・kind・移送後の署名で対応を照合し、Law の保存証拠は別に保持する。

ObjectAlgebra.objectsはbaseと各owned entityの部分対象を一つずつ含む。baseはその表のbase成分。
generatorsは全内部arrowについて保存確認済みのOperationを一つずつ含み、両端はobjectsに属する。
Opは端点が連続する有限語の全体であり、generators表をOp全体の列挙としない。
未決・反証のarrowを表から落としてObjectAlgebraを完成させない。
EquationFamilyは全Law instanceと全対象を保持し、各objects行のevaluations/holdsはindices順。
未束縛の値parameterを持つinstanceは記号的な添字族であり、対応する全域量化をScopeへ残す。
presentationsは同じ原式から生成した全scalar別EquationPresentationで、原式成立と残差零性の接続を保持する。
その接続が未決なら完成したObjectAlgebraを返さず、既に生成した対象と式を保持する。
observable_factorsは各型付き表示が使う共有Ringを重複なく並べ、全対象の同じ座標は同じfactorを使う。
AAT接続のObservableはこの有限積とし、添字ごとに型を変えない。空族は空積の一元環とする。
embedding.coordinatesは全座標を一度ずつ含み、factorはobservable_factorsの0始まり位置。
embedding.anchorはbase rootの存在Atom。各座標qのνq/εqはそのAtomの指定factorに既存の環の値を置き、
他factorと同じuniverseの他の元では零とする。単一global contextと恒等制限を使う。
ただし対象非適用またはguard=falseならAATのresidualを零とし、元のEquationPresentationの
原式差εは上書きしない。CircuitCase.whenは適用条件かつ当該成分ε≠0を表す。
この固定された有限積表示はAATへの接続に用い、一般の積環演算を問いへ追加しない。
Formalの方程式添字はLawInstance・component・残るparameterへの代入の組であり、
Law全体の成立はそのscalar成分の零性の連言として保持する。
EquationMap.componentsは型の移送で対応する全成分を覆い、zerosは全source対象で対応する
適用条件付きAAT residualの零性同値をresidual_zero_iffで検査する。
Law全体の真偽だけで成分の対応を済ませず、適用外の原式差εの非零性も違反に数えない。
extension.profilesは反証の有無にかかわらず全objectsを覆う。任意のArchitectureObjectについて、
同じU上でprofileが一致する表の読取りを使い、一致行がなければviewはnone、Lawは適用外、
その述語はtrue、方程式のresidualは零とする。Lawのrequired statusは変更しない。
同じprofileを持つ全対象対について、全parameter上の適用条件・値・residualの一致を
compatibilityに保持し、確認前にこの全域延長を完成させない。選択行の欠測には既定値を使わない。

CircuitPatternはUの全元のatom query、全順序対のrelation query、全順序対のidentification queryを
この順に持つ。relation/identificationの真値は両端のfamily所属かつ当該関係の成立である。
各区画はuniverseの位置の辞書順。CircuitCase.whenは原式・guardへpatternの値を
代入した当該componentの型付き反証条件で、soundnessはpattern一致かつwhenから当該成分のε≠0への全称含意。
CircuitDetectorは各parameter値でwhen=trueとなるcaseのexact pattern matchの選言を表す。
これは添字ごとのreject/exact/anyコードの族であり、whenを固定circuitコードの追加構文にしない。
caseのindex/componentはdetectorと一致させ、tupleの一成分の反証を他成分へ配らない。
caseが空ならreject。CircuitMapは各source対象と、そこでpatternが一致する全caseの組を覆い、
target_objectをobject_mapsで選び、対応対象でのpattern一致、whenの含意、
target detectorによる受理を検査する。最小性や全反証検出の完全性を主張しない。

関数Invariantのreturnsは元viewの返り型を包むOption型、各expressionはobject_readingとする。
SignatureAxisは関数Invariantだけを参照し、value_type=returns、selected=trueとする。
述語InvariantはLawの適用条件付きの成立を読み、roleはinstanceから得る。
添字identityは宣言・参照束縛・残るparameter署名であり、値の一致だけで軸や不変量をまとめない。
各valuesはobjects全体を覆う。評価が記号式なら全parameter域の式を保持し、有限試行に置き換えない。
これらは宣言と束縛を保持するExpressionの族であり、named viewやcaptureを含むprimitive Termへ変換しない。

ValueMapは型構造に沿う実写像である。subjectsは参照型の有限域全体を覆い、固定外部参照も明記する。
原始scalarは同じ型の恒等、Tuple/List/Set/Optionは成分ごとの写像、dataはdeclarationsの対応する
constructorとその引数の再帰的写像、Termは型付き構文木の同じ演算と各原始値の写像とする。
Map値はkey/値の参照を写し、target域上の一意な全域写像になることを確認する。
Pathはgeneratorsの名前付き対応を語へ延長し、空語と端点を保存する。
declarationsは使用するdata型とconstructorの全対応、generatorsは使用する原始arrow/correspondenceの全対応。
subjects/declarations/generatorsに未定義の位置があればValueMapを完成させない。
source/targetは各型の実際の全域であり、宣言のowner・束縛・snapshot制約を保持する。
再帰dataは有限木の構造再帰で定め、同じValueMapへのnode参照を作らない。
ValueEquivalenceは順逆ValueMapの全型域上の両逆性を確認した型で、AtomMapのfamily外全域化を使わない。
forwardはsource→target、inverseはtarget→source、left_inverseはinverse∘forward=id_source、
right_inverseはforward∘inverse=id_target。型の全域上の両逆性と部分的な値の一致を区別する。

ObjectAlgebraMap.object_mapsはsourceの全対象を覆い、baseをtarget.baseへ写す。
base行のmapはconfiguration_mapと一致する。各対応のsource/targetは両ObjectAlgebraの該当する
方程式族・detector・generator・不変量・axisを指し、宣言とparameterの移送はdeclarationsに従う。
各mapの候補は同じcorrespondence総写像をactionとして持ち、対応する部分対象の保存を確認する。
equations/invariants/signatureの各対応はsourceの全添字族を覆い、requiredの同値、適用条件と成立の同値、
関数値の運搬、述語の同値、selectedの同値とcoordinateの可換性を、それぞれ全対象・全parameterで検査する。
InvariantMapのkindは両端と一致し、predicateのchecksはequation_holds_iff、functionのchecksは
invariant_transportを使う。SignatureMap.selectedは両axisのselected値のequal、checksはsignature_transport。
operation_mapsはsourceの全generatorを覆う。naturalityは対応generatorと両端のobject_mapsから作る
二つの総写像をU全域で比較する。この対応を語へ延長して全Op上の恒等・合成保存を得る。
transportsは対応するlocal/change/relationの全宣言を覆う。clausesはlocalの全read・公開参照、
changeのguard・全更新項、relationの左右の語を宣言順に保持し、arguments/valuesとの可換性を検査する。
relation の arguments は型全域のまま、各 commutes は source guard が真の全割当てについて、
実像での target guard の成立と当該辺の名前付き語・端点・作用の運搬を表す。
適用は guard の真偽で決め、関係自体の成立とは区別する。target の追加適用行は許し、
必要な guard が未知なら理由付き未決とする。左右の clause は対応する宣言式のまま保持する。
local の arguments は型全域のまま、commutes は source guard が真の全割当てについて、
実像での target guard の成立と公開 read の値の可換性を表す。target の追加適用行は許し、
未確定の適用条件は理由付き未決として保持する。
これらは宣言式の運搬であり、局所診断や候補探索の実行を追加しない。
全条件が確認済みの場合だけObjectAlgebraMapを返す。対応名や型が揃わなければcondition_failed、
型の合う保存条件が偽なら反証、必要な等値を決める算法がなければunsupported_algorithmを保持する。

追加Predicateのoperandsは、required_iffが二つのLawInstance、applicability_iffとequation_holds_iffが
二つのLawInstanceと対応する二つのObjectComponent、profile_compatibleが二つのObjectComponentと
それぞれのCircuitPattern、circuit_soundがpattern/whenと
当該成分のlhs/rhs Expression、circuit_matchesがpatternと
ObjectComponent、impliesが二つのBool Expression、circuit_acceptsがCircuitDetector/pattern/whenとする。
residual_zero_iffは、source側のEquationFamily、LawInstance、ObjectComponent、component path、
続いてtarget側の同じ四値をoperandsに持つ。component pathは非負のZ値からなるListのnodeとする。
各familyのembeddingと適用条件から比較するresidualを復元し、原式差εだけを比較しない。
circuit_acceptsはwhenが真の全parameterでdetectorがpatternを受理する命題。
CircuitMap.matchingはtarget patternのtarget_objectにおけるcircuit_matches、when_impliesはimplies、
acceptedはtarget detectorへのcircuit_acceptsを使う。invariant_transportとsignature_transportは
source/targetのExpressionとValueMap、naturalityが等式左辺・右辺のAtomMap、inverse_mapsが
合成順の二つのValueMap、declaration_transportがsource/targetのExpressionとarguments/valuesとする。
各量化域をquantifiersに保持し、参照先の写像と式から命題を再構成できるようにする。

## 4. 候補域、局所構造、方程式

| Type | Payload |
| --- | --- |
| Domain | `{kind:"type",type:T}` / `{kind:"finite",type:T,elements:Ref[]}` / `{kind:"product",factors:Domain[]}` / `{kind:"module",module:Ref}` / `{kind:"states",space:Ref}` / `{kind:"candidates",space:CandidateSpace}` / `{kind:"solutions",solutions:Ref}` / `{kind:"image",map:StateMap,source:Ref}` / `{kind:"rational_polyhedron",type:T,halfspaces:Halfspace[]}`（像・ファイバーの詳細は §5） |
| StateSpace | `{base:Architecture,slots:Slot[],state_type:P}` |
| StateMap | `{source:Domain,target:Domain,kind:"expression",expression:Expression}` / `{source:Domain,target:Domain,kind:"finite",pairs:[Ref,Ref][]}` / `{source:Domain,target:Domain,kind:"affine",linear:ModuleMap,offset:Vector}` / `{source:Domain,target:Domain,kind:"change",base:Architecture,change:QName,instances:Ref[]}` / `{source:Domain,target:Domain,kind:"compose",first:StateMap,second:StateMap}` / `{source:Domain,target:Domain,kind:"guarded_affine",coordinates:Module,value_type:T,instances:{key:Ref,guard:Bool|AffinePart,values?:AffinePart}[]}` |
| CandidateSpace | `{kind:"change"\|"identity",base:Architecture,bindings:Binding[],change?:QName,parameters:Domain,states:StateSpace,action:StateMap,instances:{subject:Ref,positions:Nat[]}[],guards:Expression[],requirements:LawInstance[]}` |
| SolutionSet | `{domain:CandidateSpace,requirements:LawInstance[],representation:SolutionRepresentation}` |
| EquationSpace | `{base:Architecture,variables:{position:Position,type:P}[],fixed:Slot[],parameters:Domain,requirements:LawInstance[]}` |
| EquationSolutionSet | `{domain:EquationSpace,representation:SolutionRepresentation}` |
| Context | `{base:Architecture,locals:{declaration:QName,bindings:Binding[]}[],carrier:TypedValue[],dependencies:Slot[],readings:{expression:Expression,type:T,domain:Domain}[],law_coordinates:LawInstance[]}` |
| ContextMap | `{source:Context,target:Context,images:Nat[],restrictions:StateMap[]}` |
| Overlap | `{left:Context,right:Context,context:Context,left_projection:ContextMap,right_projection:ContextMap}` |
| Cover | `{base:Context,patches:Context[],overlaps:Overlap[],adequacy:Proposition}` |
| Topology | `{contexts:Context[],maps:ContextMap[],generators:Cover[],covering_sieves:{base:Context,arrows:ContextMap[]}[]}` |
| LocalSystem | `{base:Architecture,laws:LawInstance[],change?:QName,contexts:Context[],maps:ContextMap[],cover:Cover,topology:Topology,semantic_states:{context:Context,parameters:SolutionSet,state_image:Domain,action:StateMap}[],equation_states:{context:Context,space:EquationSpace,solutions:EquationSolutionSet}[],restrictions:{side:Side,arrow:ContextMap,map:StateMap}[],coefficients:{side:Side,context:Context,module:Ref}[],coefficient_restrictions:{side:Side,arrow:ContextMap,map:Ref}[],actions:Action[],state_comparisons:{context:Context,map:StateMap,conditions:Proposition[]}[],sheaf_checks:{scope:"cover"\|"topology",side:Side,proposition:Proposition}[],presentations:EquationPresentation[],polynomial_inclusions:{along:ContextMap,map:RingMap}[],residual_restrictions:{along:ContextMap,state_projection:StateMap,residual_projection:StateMap,commutes:Proposition}[],conditions:Proposition[]}` |
| EquationPresentation | `{instances:LawInstance[],domain:Domain,ring:Ring,coordinates:{instance:LawInstance,component:Nat[],lhs:Expression,rhs:Expression,nu:Ref,epsilon?:Ref}[],witness_ideals:Ideal[],required_ideal:Ideal,evaluation?:RingMap,context:Context}` |
| Ring | `{kind:"scalar",scalar:"Z"\|"Q"\|["Fp",String]}` / `{kind:"polynomial",base:Ring,variables:{position:Position,type:P}[]}` / `{kind:"finite_functions",domain:Domain}` |
| Polynomial | `{ring:Ring,parameters?:Parameter[],terms:{coefficient:Ref,powers:Nat[]}[]}` |
| FiniteFunction | `{ring:Ring,values:Ref[]}` |
| RingMap | `{kind:"polynomial",source:Ring,target:Ring,images:Polynomial[]}` / `{kind:"finite_functions",source:Ring,target:Ring,basis_images:Ref[]}` / `{kind:"identity",source:Ring,target:Ring}` |
| Ideal | `{ring:Ring,parameters?:Parameter[],generators:Ref[],kind:"witness"\|"obstruction"}` |

Domain.elements、Context.dependencies/carrier、Cover.patches/overlaps等は意味上の集合表。
Domain.kind=product は factors の順の直積を表し、全要素を展開して保持しない。
空の factors は Unit の一元。各因子は型を持ち、元 parameter と subject の対応を保つ。
StateMap.kind=change は同じ base 内の instances に宣言 change を同時適用する生成写像であり、
source の元 parameter tuple から target の更新後状態を計算する。全候補の pairs 表を要求しない。
その source・target・型・instance の対応と、元更新式への一致を検査する。
有限StateMapのpairsはsourceの全元を一回ずつ含み、像はtargetに属する。
ContextMap U→Vの制限は状態・係数ともV→U。imagesはsource.carrierの各元のtarget位置。
carrierの順序はserializationだけに用い、元の同一性を位置番号に置き換えない。
ContextMap自身の写像向きと値の制限の向きを取り違えない。
Topology.covering_sievesは生成した有限圏の全covering sieve。各arrowsはbaseを終域とする射の集合で、
前合成に閉じる。恒等・引戻し・推移性と、generatorsから生成した最小性を有限閉包の過程から検査する。
sheaf_checksのcoverはLocalSystem.cover、topologyはLocalSystem.topologyの検査範囲を指す。
sheaf条件の真偽は局所状態系を構成できることとは別の命題である。
Context.readingsの各値座標は式・束縛・型・実際の像を持つ。dependenciesは式の依存位置であり、
読みの権限と同一視しない。和が読めるだけでは各項の値が公開されたことにならない。
局所のparametersは許可された全候補parameterを局所で可視なLawだけで制限したSolutionSet。
state_imageはその局所actionによる実状態の像であり、globalなLaw解集合の射影に置き換えない。
Sideは`"equation"|"semantic"`。Domain.kind=solutionsはSolutionSetまたはEquationSolutionSetを参照する。
Domain.kind=imageのsourceはCandidateSpace、SolutionSetまたはEquationSolutionSetであり、mapの定義域と一致する。
using省略時は固定対象を読むUnit parameter域のCandidateSpaceを核が生成する。
このkind=identityではchangeを省略し、actionは恒等、guardsは空、許す追加変更はない。
kind=changeではchangeを必須とする。方程式側の全fiberはEquationSpace/EquationSolutionSetで別に保持し、
その解を許された候補変更へ変換するにはstate_comparisonsの実写像と条件の確認を要求する。
EquationSpace.variablesはusingのchangeの`with`が更新するfieldの全成分だけを持ち、
fixedは残る依存slotを全て列挙する。fixedの値はbaseの観測環境に固定し、未観測なら同じ未知slotを保持する。
usingなしではvariables=[]、parametersはUnit、依存する全slotがfixedに入り、自由位置を補わない。

SolutionRepresentationは`{kind:"empty",certificate:Ref}`、`{kind:"finite",values:Ref[]}`、
`{kind:"affine",particular:Vector,directions:Module,embedding:ModuleMap}`、
`{kind:"rational_polyhedron",equalities:ModuleMap,rhs:Vector,inequalities:ModuleMap,upper_bounds:Vector,certificate:Evidence}`、
`{kind:"symbolic"}`、[有限部品表示](#共通の有限修復問題と明示選択)の
`{kind:"factored",problem:RepairProblem,range:ChangeRange}`の閉じたunion。記号表示は空集合を意味しない。
有限解の値はparameter tuple、アフィン解はparticular+embedding(directions)。
SolutionSetの表示は元changeのparameter座標上に戻し、domain.instancesと元のPositionへの対応を保つ。
guardの消去等で再parameter化した場合も、particularとembeddingには元parameterへの復元写像を合成する。
表示が元の全解を尽くすことを検査し、directionsの表示次元だけで一意性を判定しない。
`rational_polyhedron` は同じ元 Q 座標上の `equalities·x=rhs` と `inequalities·x<=upper_bounds` の交わり。
`certificate` には空、一意、複数の区別と再検査に使う座標があり、保存結果から参照できる。
EquationSolutionSetの表示はEquationSpace.variablesの状態座標であり、Assignmentの座標と混同しない。
作用後の状態が同じでも異なるparameterを潰さず、実状態への商はActionで保持する。

Positionは`{kind:"observation",field:FactPointer,component:Nat[]}`または
`{kind:"parameter",subject:Ref,name:String,component:Nat[]}`。
observationのcomponentはfield値の成分位置で、scalarでは空。EquationSpace.variablesはobservationだけを使い、
changeの自由parameterそのものを方程式の自由な状態位置と取り違えない。
アフィン用の固定長Tupleはcomponentでscalar成分へ分解する。一般のList/data変数はcomponent=[]で
宣言型全体を保持し、観測済みの長さやconstructorによる有限展開を自由状態の全域としない。
方程式の成分位置は元ASTの等号出現とtuple位置を保持する。
同じscalar型の全required座標は同じ環と共有記号を使う。νは元の項から作った多項式差、
εは対象における評価を同じringへ定数として戻したPolynomialまたはFiniteFunction。
欠測ならepsilon/evaluationを省略し理由を残す。
各Polynomialは零係数を除き、同じpowersをまとめ、powersの辞書順に並べる。零多項式は空terms。
各powersの長さはring.variables数。parametersを持たないPolynomialのcoefficientはbaseのscalar型。
RingMap.imagesはparametersを持たないPolynomialで、sourceの各変数のtarget上の像を
sourceの変数順に並べ、同じscalar baseを保つ。
Z/Q係数環で未束縛のZ/Q引数が残るPolynomialは、非空のparametersを宣言順に持つ引数付き族とする。
名前は一意で、各引数域は宣言型の全域。ringの変数へ引数を追加せず、各代入で同じringの元を返す。
この族のcoefficientだけは、baseのscalar値または同じparametersを持つscalar型のExpressionを参照できる。
Expressionは元の束縛を保持し、全引数代入で定義された値を返す。観測位置は共有ringの変数として保持し、
引数や観測値へ取り違えない。代入後に係数を評価し、零項を除き、同冪を集約する。
代入前の零項除去は全引数で恒零と確認された項だけに行う。εの族は各代入で定数多項式になる。
引数に依存しないと確認できた族はparametersを省略した通常のPolynomialで表せる。
Scopeの全域量化だけを根拠に、通常のPolynomialのcoefficientへExpressionを入れてはならない。
scalar ring上のPolynomialはpowers=[]の定数、RingMap.images=[]である。
finite_functionsのdomainは有限の全共有代入域D、各FiniteFunction.valuesはDのcanonical順のZ値。
νは各代入でguardが成立し左右が異なることの指示値0/1、εは実対象代入のZ値を全Dへ戻した定数関数。
元のZ評価値はEvaluation.partsへ保持する。basis_imagesはDの各特性関数の像で、
環準同型の単位・積・和の保存を検査する。有限関数環の対象評価のtargetはscalar Z。
Ideal.generatorsは同じringのPolynomialまたはFiniteFunctionであり、異なる表示を混在させない。
Idealの非空parametersは同じ引数域上のideal族を表す。各生成元は通常の多項式か、
同じparametersを持つ多項式族とし、同じ引数を一斉に代入してidealを生成する。
引数欄のないIdealへ多項式族を直接入れない。witness idealは各引数におけるνの生成idealであり、
全引数を走るrequired idealとは区別する。後者を通常のIdealで保存する場合は、全引数の生成元が
生成するidealと等しい有限生成元を計算する。アフィン族では定数項と各独立引数の係数が生成元となる。
EquationPresentationの各座標とwitness idealは元Lawの引数に対応し、異なる族の引数を暗黙に結合しない。
読取り処理はparametersの有無を判定してから係数・生成元を消費する。従来のparameterなしの
payloadは変更しない。引数付き族に未対応の読取り処理は、それを通常の多項式として読まず拒否する。
保存再利用は入力から族と全域の対応を再構成して照合し、有限標本の一致で代用しない。
EquationPresentationのcontextは全支持の基底で、そのAAT接続の制限は恒等だけとする。
局所の状態制限W→Vと残差射影の可換性はresidual_restrictionsに保持する。
支持型の局所多項式表示ではContextMap V→Wに対してK[X_V]→K[X_W]の環包含を
polynomial_inclusionsに保持し、逆向きの環制限を仮定しない。
一般条件に多項式realizationを作れない場合は元Expressionを保持して非対応を返す。
Idealの零性やideal membershipを、εの零性へ読み替えない。

## 5. 線形表示、診断、修復、商

| Type | Payload |
| --- | --- |
| Module | `{ring:Ring,generators:TypedValue[],relations:Ref[][],free_rank:Nat,torsion:String[],construction:{name:"free"\|"kernel"\|"image"\|"quotient"\|"direct_sum",arguments:Ref[]}}` |
| Vector | `{module:Module,coordinates:Ref[]}` |
| ModuleMap | `{source:Module,target:Module,columns:Ref[][]}` |
| Action | `{side:Side,stage:"allowed"\|"lawful_fiber",parameters:Domain,states:Domain,map:StateMap,parameter_kernel?:Module,stabilizer?:Module,effective?:Module,quotient?:ModuleMap,conditions:Proposition[]}` |
| Complex | `{modules:Module[],differentials:ModuleMap[],last_diagnosable_degree:Nat,cover:Cover,convention:"increasing"\|"ordered"}` |
| CochainMap | `{source:Complex,target:Complex,components:ModuleMap[]}` |
| Cohomology | `{complex:Complex,degree:Nat,cycles:Module,boundaries:Module,module:Module,inclusion:ModuleMap,projection:ModuleMap}` |
| Class | `{cohomology:Cohomology,representative:Vector,coordinates:Vector}` |
| Diagnostic | `{kind:"finite_matching",side:Side,system:LocalSystem,degree:Nat,matching:Domain,global:Ref,restriction:StateMap,fibers:{matching:Ref,preimage:Ref}[],conditions:Proposition[]}` / `{kind:"affine_cech",side:Side,system:LocalSystem,degree:Nat,complex:Complex,space:Cohomology,class?:Class,local_sections:Vector[],conditions:Proposition[]}` |
| Assignment | `{domain:CandidateSpace,entries:{subject:Ref,parameters:Ref[]}[]}` |
| Repair | `{domain:CandidateSpace,solutions:SolutionSet,parameters:Assignment,steps:{subject:Ref,change:QName,parameters:Ref[]}[],object:Architecture,rechecks:Proposition[],local_lift?:StateMap}` |
| Quotient | `{domain:Ref,view:QName,bindings:Binding[],classes:Domain,projection:StateMap,representation:QuotientRepresentation,law?:QName,evaluations:Evaluation[],descent?:StateMap,fiber?:Domain}` |
| Comparison | `{kind:"value"\|"word"\|"action"\|"relation",left:Ref,right:Ref}` / `{kind:"diagnostics",left:Diagnostic,right:Diagnostic,along:Operation,cochain_map?:CochainMap,cohomology_map?:ModuleMap,kernel?:Module,cokernel?:Module,class_transport?:Proposition,finite_map?:StateMap,conditions:Proposition[]}` |
| ObservationPlan | `{request:String,requirements:{field:FactPointer,dependents:Ref[],locations:Location[]}[],blockers:Issue[]}` |

Moduleの`direct_sum`は、`arguments`に置いた二つのModuleの直和を表す。
整数修復の全解では、共有側に残る核と隠れた内部核をこの順に置き、
両者の基底を並べた自由係数から元Assignmentへ戻す。
これはnativeの型付き構成にも現れる。保存用の射影では他のModule構成名と同様に、
補助的な`construction`を省いて生成元・関係・階数を保持する。

Moduleのringはscalarに限る。各relationとVector.coordinatesの長さはgenerator数。
ModuleMap.columnsはsource生成元ごとのtarget座標列で、その長さはtarget生成元数。
係数Refはそのringの正確な原始数値。零サイズ行列も始終Moduleで寸法を保持する。
free_rankは自由部、Q/Fpのtorsionは空、Zのtorsionは1より大きい正の整数文字列で、
各要素が次を割る順とする。部分加群・商は包含・射影の実写像を別nodeとして残す。
Cohomology.inclusionはcycles→指定次数のModule、projectionはcycles→cohomology.module。
Class.representativeは指定次数のcocycle、coordinatesはcohomology.moduleの元。
Complexは指定次数までの診断に必要な次の微分を含み、d²=0を検査する。
finite_matchingのdegreeは0または1だけに対応し、それ以外はunsupported_algorithm。
degree=0はmatching/globalの対応、degree=1は大域解の存在を返し、有限集合に加群を無理に構成しない。

局所解が空または未決なら対象classを生成しない。空のlocal_sectionsだけから零類を作らない。
diagnostics比較は実写像を生成した条件を保持し、群のrankの一致だけで保存としない。
finite_matchingのglobal/preimageはsideに応じたSolutionSetまたはEquationSolutionSet。
アフィン比較ではcochain_map/cohomology_map/kernel/cokernelを全て要求し、degree=1ではclass_transportも要求する。
degree≠1は対象classを持たず、診断群の実写像の同型性だけを問う。
有限比較ではfinite_mapとその全単射性・状態対応を要求する。
Actionのstage=lawful_fiberで、x=x0+AtとLaw Lx=cに対するparameter_kernelはker(LA)、
stabilizerはker A、effectiveは実状態像A(ker(LA))。quotientはker(LA)からこの実像への全射。
stage=allowedはLawを課す前の作用で、parameter_kernelを省略し、effectiveはim Aとする。
存在・群作用・自由推移性の条件を別々に確認する。
同じ値型を持つという理由だけで係数や群作用を生成しない。

Assignmentは元changeのparameter割当てを表す結果専用型で、Lawの原始型へ追加しない。
entriesはdomain.instancesの各subjectを一度ずつ含む意味上の集合表であり、順序は意味を持たない。
各parametersはchangeの第2以降のparameterを宣言順に持ち、各Refの型はその宣言を束縛した型と一致する。
domain.kind=identityではentries=[]とし、Unit parameterの唯一の割当てを表す。
核は有限値やアフィン表示の代入を元parameterへ戻し、当該候補域に属するAssignmentとして検査する。
同じCandidateSpaceとは、同じ基準Architectureのroot・reading・overrides、changeまたはidentity、
解決済みの束縛、change instance族、guardと元parameter域を持つ生成候補域を指す。
この同一性は元の入力と標準構成で検査し、node番号・表示基底・共有の有無には依存しない。
単に同型な別の候補域を同一視しない。

Assignmentの等値は同じsubjectの各元parameterについて宣言型の等値を取る。
同じ値行を異なるsubjectへ割り当てたもの、または同じ状態を生む異なる元parameterは区別する。
元parameterへの復元が同じ割当てを重複表示した場合は一つと数える。

Repair.parametersはsolutionsの唯一のAssignmentを指す。
stepsは同じsubjectごとに同じ元parameter値を持ち、changeはdomain.changeと一致する。
この割当てとobjectは表示基底や証拠の選び方によって変わらない。
核は全解の一意性、確定した具体値、解所属と再代入をrepair構成条件として検査する。
他の候補の適格性が未決なら、それを飛ばして既知の一解を唯一としない。
全補完で一意性が成立しても唯一の割当てや更新後の値が異なれば、具体的なRepair/objectは未生成とする。
未完了時は構成済みの全解表示や存在証拠を保持し、暫定候補をそのままRepair/objectとして扱わない。
SolutionRepresentation.particularは解集合の表示用特解であり、一意性を示すものではない。

QuotientRepresentationは `{kind:"finite",fibers:{image:Ref,preimage:Domain}[]}`、
`{kind:"affine",image:Module,kernel:Module,map:ModuleMap,offset:Vector}`、
`{kind:"rational_polyhedron",view_type:Type,linear:ModuleMap,offset:Vector}` のいずれか。
有限Quotientのclassesは候補値の同値類の集合、projectionは各候補からその同値類への全域写像。
fiberのimageはその同値類、preimageは同じ候補集合。空の商も元のdomain/typeを保持する。
アフィン商は元のparameter域上の実像とoffsetを保持し、周囲の格子全体へ拡大しない。
descentは十分性成立時の商からLaw評価族への実写像。十分性のPropositionは商の後に別nodeで作る。
Lawの十分性反証には同じview値を持ち、Law評価族が異なる候補対をEvidenceに残す。

有理多面体の商は `representation:{kind:"rational_polyhedron",view_type:Type,linear:ModuleMap,offset:Vector}`。
`domain` は元 `SolutionSet` の参照、`projection` はその元座標から View の実像へのアフィン写像。
`classes` は像の `{kind:"rational_polyhedron",type:Type,halfspaces:Halfspace[]}`。
`Halfspace={coefficients:Q[],upper:Q}` は内積が upper 以下である条件。
像の座標は Q または Tuple 成分を左から深さ優先で平坦化した順で、矛盾行は空の像、空の行列は全座標域を表す。

`fiber.at` を指定した場合は `fiber:Domain` を追加する。ファイバーの `halfspaces` は元等式の正・負、
元不等式、固定 View 値の各等式の正・負をこの順で並べたもの。
`solutions` と `at` で元の解集合と指定した値を参照する。ファイバーの座標は元 `SolutionSet` の
`domain` が指定した元 parameter 順の Q の Tuple で、証拠点をそのまま元 Assignment に戻せる。
`outcome` は `empty`、`unique`、`multiple`。矛盾なら非負結合の `contradiction`、一意なら点と
各座標を固定する `coordinate_bounds`、非一意なら異なる `point` / `second` を保持する。
現在の入力と問いで実像・元半空間・指定値・証拠を再構成して保存結果を照合する。

`guarded_affine` は、同一係数域ZまたはQ上で選択した完全なアフィン域のLaw評価族を表す。
`AffinePart={linear:ModuleMap,offset:Vector}` とし、各linearのsourceはcoordinates、
offsetのmoduleはそのlinearのtargetとする。coordinatesは商の実像の基底であり、
classのview値は商のoffsetとこの基底の線形結合で復元する。周囲の整数格子へ延長しない。
instanceのkeyは元Lawの宣言順の全引数Tuple。guardがBoolなら固定した適用可否、
AffinePartならその全座標が零のときだけ適用する。guard=falseの行はvaluesを省略し、keyを保持する。
その他の行はvaluesを持ち、value_typeに従って左右それぞれを平坦化した順のアフィン値を復元する。
targetは `Set<(key,Option<(lhs,rhs)>)>` の型Domainであり、適用時をsome、非適用時をnoneとする。

選択域の完全なparameter座標uにおいて、商がQu+a、非空guardが既知係数の等式連言Bu=d、
左右値がEu+bのとき、BとEの双方が商の核を零へ写すことを検査する。
Zでは整数核、Qでは有理核を使う。この条件で適用可否と適用時の左右値が各fiber上で一定となり、
実像へのliftの選択によらず降下する。guardが空なら左右値を評価せずnoneを返す。
不足する観測・構成条件の未確定・実行停止は空域と区別する。不等式、選言、非線形guardの一般的解法は含めない。
反証の候補対は非空guardの実解u₀と核方向kからu₀,u₀+kを取り、元Assignmentへ復元し、
通常評価器で同じview値と異なる型付き評価族を確認する。

ObservationPlanは数学的な最小観測集合を主張せず、未観測と可視性不足・非対応をblockersで区別する。

### 共通の有限・整数アフィン修復問題と明示選択

RepairProblem は、元 CandidateSpace、選択 Law と束縛、常時変更できる instance と有限の変更単位を
同じ owner の下で保持する結果型である。核が生成した部品の許容関係・共有条件・元 parameter への
復元は内部で共有する。公開保存表現には計算の処理履歴や索引のダンプを追加しない。
ChangeRange は同じ RepairProblem と許可した変更単位の有限集合を保持する結果型である。
scopes の ranges は ChangeRange を要素とする型付き List とし、各要素の修復可能性と
真部分集合の修復不能性、一覧の完全性を区別して保持する。

| Type | Payload |
| --- | --- |
| RepairProblem | `{domain:CandidateSpace,requirements:LawInstance[],internal:Domain,units:Domain,inputs?:{view:QName,bindings:Binding[],fields:FactPointer[],domain:Domain}}` |
| ChangeRange | `{problem:RepairProblem,enabled:Domain}` |
| Selection | `{domain:CandidateSpace,solutions:SolutionSet,parameters:Assignment,object:Architecture,rechecks:Proposition[]}` |

RepairProblem、ChangeRange、Selection、RepairObservation は結果専用の Type とし、Law の原始型へ追加しない。
ranges のNode.typeは `["List","ChangeRange"]`、payloadは既出ChangeRangeへのRefのarrayとする。
各ChangeRangeは同じRepairProblemを指し、enabledの集合が同じ要素を重複させない。
internal と units の要素は change の entity instance であり、互いに交わらず domain.instances を分割する。
enabled は同じ units の部分集合。RepairProblem の domain は範囲を課す前の全候補域を表す。
範囲で絞った SolutionSet も同じ domain を持ち、範囲を満たす元 Assignment の部分集合である。
有限の全解を列挙せず保持する場合の SolutionRepresentation は
`{kind:"factored",problem:RepairProblem,range:ChangeRange}` とする。
共有された部品は現在の三入力とこの生成条件から再構成・検査する。
整数アフィンのSolutionSetは、既存のaffine表示で元parameter座標の原点と全整数核を保持する。
内部消去で隠した自由度も核へ戻し、同じ状態を作る異なる元Assignmentを同一視しない。
整数の候補域は元parameterの整数加群とguardを保つ。有限の変更単位と、無限の候補域を区別する。
候補番号の対応はexecution仕様に従い、番号自体を元Assignmentの恒久的identityにしない。
意味を確定しない暫定表示を完全な SolutionSet として返さない。

Selection.parameters は利用者が apply へ渡した元 Assignment そのものであり、
Repair.parameters のように全解の唯一の元であることは要求しない。
rechecks は solution_member、範囲の固定条件、更新式と元 Law の検査を保持する。
内部ではこれらを Proposition として追い、保存時は §1 の既存射影と同様に、
再導出する成立証拠を除き、選択した元 Assignment と object、および参照先を保持する。
Selection の構成に失敗した場合、候補と解集合は残せるが Selection/object は生成しない。
所属を未確認のまま、表示行・node ID・表示用特解を採用済みの Assignment にしない。
保存された Selection は現在の三入力による所属・復元と照合し、保存済みの成功表示だけで採用しない。
原始事実の由来と、選択した候補から生成した対象の由来を区別する。

### 有限修復の観測要求

RepairObservation は needed の欠測理由用ObservationPlanと別の結果型であり、有限入力候補族についての十分性を表す。

| Type | Payload |
| --- | --- |
| RepairObservation | `{problem:RepairProblem,range:ChangeRange,goal:"decision"\|"assignment",reading:{view:QName,bindings:Binding[]}\|{plan:RepairObservation},requirements:{field:FactPointer,dependents:Ref[],locations:Location[]}[],sufficient:Proposition,cases:{values:Ref[],inputs:Domain,possible?:Proposition,common?:Proposition}[],counterexamples:{kind:"decision_difference"\|"no_common_assignment",inputs:Ref[]}[],solutions?:SolutionSet}` |

RepairProblem.inputs.fieldsは入力viewで補完する未観測の原始位置をcanonical順に並べ、domainはその順の型付きTupleの合法な有限族を表す。
入力domainは `{kind:"input_completions",base:Architecture,view:QName,bindings:Binding[],fields:FactPointer[],value_type:Type}`、
観測群は `{kind:"observation_fiber",domain:Domain,fields:FactPointer[],values:Ref[],value_type:Type}` のDomainで表す。
前者は現在入力の合法な有限補完、後者は指定位置の値が一致する部分域であり、内部索引や全候補表を保存payloadへ展開しない。
入力domainのfieldsが空なら入力値は空Tuple一つとなる。value_typeは元field型を並べたTuple型を保ち、観測群でも親domainと同じ入力Tuple型を保つ。
既知の位置は現在値に固定し、仮の補完を原始観測の由来にしない。空族は問題の構成条件の失敗とする。
RepairObservationのcasesはrequirements上の値が等しい入力群を表し、inputsは同じ問題の入力domainの部分域。
possibleは群内で可否が一定の場合だけ保持し、commonは群全体に共通の元Assignmentの存在命題である。
commonはassignmentを求めた場合にだけ生成し、各群の全解表示を未要求のまま公開しない。
同じ原始位置を別の未知として扱うcaseや、型・ownerの違う元parameterを交差に混ぜない。
反例のinputsはこのdomainの実際の型付き入力値を指す。decision_differenceは可否が異なる二点、
no_common_assignmentは全入力が修復可能でも共通の元Assignmentがない群である。全入力が修復不能な群をこの不足理由にしない。
十分な要求集合を求めた場合、counterexamplesは各残した読取りを除くと不十分になる候補群を保持できる。

requirements、cases、counterexamplesは表示・検査用であり、匿名recordやindexからのCLI射影を追加しない。
利用者はplan全体をobserveへ渡すか、原始情報を現在のArchMapに反映して同じ問いを実行する。
requirementsが空で完全な共通解を確定した場合だけ、回答の最上位solutionsを生成する。
未完了のケース・全解・十分性は表示上のpartialに留める。保存後は入力族・観測値・範囲・群の交差と反例を
現在の三入力から検査し、成功Boolやdigestだけで採用しない。通常出力へ内部索引や実行計数を加えない。

メモリ内の再観測は、前回のnative結果が持つ純粋な有限関係の共有を利用できる。
内部の再利用部品は保存payloadへ追加せず、回答・node・支持・証拠は現在入力の新しい導出とする。
前回graphの参照番号・source・成功判断を現在の結果へ持ち込まない。
保存JSONの読込みはnativeな前回結果を構成する入口ではなく、現在の導出との照合である。

### 再観測の結果

`reobserve` は標準出力で `archsig.reobservation.summary/1`、保存時は `result.json` に
`archsig.reobservation/1` を返す。共通欄は `format`、`semantics`、`status`、`exit_code`、`issues`。
`previous` / `current` の各段階は、要約では通常の回答要約を返す。保存時は各段階の入力表・問い・回答と、
通常の `run` と同じ保存射影を施した値・条件のグラフを保持する。
入力検査で停止した場合、失敗した段階は issue の `stage` に記す。
中断された段階の要約には、その中断の終了コードを記す。評価前に停止した現在段階の欄は省略する。保存先の `inputs/` に前後の Law・ArchMap と指定した対応表を、
`inputs/definitions/` に前後の Atom 定義を保持する。各段階の node 参照は同じ段階の node 表で解決する。
SHIGURE 問いまたは混在問いを含む再観測では、`shigure` 欄に `transitions`（各要求 ID の前後 status と変化有無）、`delta_slots`（前後 ArchMap 間の差分スロット）、`snf_reuse`（AAT 第 19 章 `reused_snf`・`umv_verified`・`reeval_verified`）を出力する。

対応表を用いた再観測は `assembly` に `assembly_status`、`observations`、`layout_missing`、`candidates` を返す。
観測対応の各行は前回の `needed` と、見つかった現在の `observed` を持つ。
候補行には `participant`、`previous_candidate`、`current_solve`、`status`、
候補所属に関係する現在の `missing`、現在の apply が成立した場合の `selected_candidate` がある。
具体的な更新に必要な欠測は現在段階の `apply` の理由に記す。
`status` は `retained`、`excluded`、`undetermined`。判定不能は `reason` で組立て配置の欠測、
候補の欠測、前回 Assignment または現在 solve の未確定、候補域の不適合、中断を区別する。
保持した場合は `current_assignment` として、
現在主体と宣言順の型付き parameter 値の `entries` を返す。`current_solve` は前後の表示 node 番号に
依存せず、現在段階の回答 ID を指す。その回答の `solutions` から現在の候補域と導出を確認できる。
この継続結果は現在の元 Law・更新・適用条件を使った所属確認である。
Law の意味保存は独立した保存検査の命題として扱う。

### 整数修復の観測要求

計算仕様の適用条件を満たす整数入力族にもRepairProblem.inputsとRepairObservationを使う。
入力domainは`{kind:"integer_input_completions",base:Architecture,view:QName,bindings:Binding[],fields:FactPointer[],value_type:Type,coordinates:Module}`。
fieldsは未観測の原始Z位置のcanonical順、value_typeは同順のZのTuple、coordinatesはその自由整数Moduleである。
原始位置・既知値・型・ownerは現在入力に属し、仮の入力点を観測済みAtomの由来にしない。

整数RepairObservationは上記の共通fieldに、
`affine:{parameters:Module,inputs:Module,equations:ModuleMap,rhs:Vector}`を持つ。
equationsの始域はparametersとinputsのこの順の直和、終域はrhsのModuleであり、
guard・Law・範囲外固定を合わせた`A p+B x=c`を保持する。parametersは元change parameterのModule。
無限の観測群をcasesへ列挙せず、casesは空列とし、この有限な関係とrequirementsで全群を表す。
十分性は全群に対する命題であり、個々の観測結果のpossible/commonを一つの値へ潰さない。
counterexamples.inputsは入力domainに属する実際の整数Tupleへの参照である。
requirementsのdependentsは、その読取りを除いたときの反例の命題を指す。
全入力が修復不能なら追加読取り不要であり、修復可能な入力があるのに共通解だけがない場合と区別する。
requirementsが空のassignmentの共通SolutionSetは、元parameterの全整数fiberを保持し、
通常の明示候補・所属・適用・元Law検査へ接続する。
保存後の検査は、現在の三入力から入力域・整数系・像/整除・反例と共通fiberを再導出して照合する。

## 6. 証拠と理由

Evidenceは結果専用。`{kind:EvidenceKind,data:EvidenceData}`をpayloadとする。

| kind | data |
| --- | --- |
| evaluation | `{instance:LawInstance,lhs:Ref,rhs:Ref,residual?:Ref}` |
| finite_exhaustion | `{domain:Domain,checked:Nat,instances:Ref[]}` |
| counterexample | `{bindings:Binding[],paths:Ref[],left:Ref,right:Ref,facts:FactPointer[],action_difference?:AssemblyActionDifference,overlap?:AssemblyOverlap,law_transport?:AssemblyLawTransport,parameter_transport?:LawParameterTransportFailure,condition_detail?:String,repaired?:{side:"left"\|"right",object:Architecture,slot:Slot}[]}` |
| linear_solution | `{map:ModuleMap,rhs:Vector,solution:Vector,recheck:Proposition}` |
| linear_inconsistent | `{map:ModuleMap,rhs:Vector,annihilator:Vector,pairing:Ref,modulus?:DecimalNat}` |
| rational_polyhedron | `{equalities:ModuleMap,rhs:Vector,inequalities:ModuleMap,upper_bounds:Vector,outcome:"empty"\|"unique"\|"multiple",contradiction?:Vector,point?:Vector,second?:Vector,coordinate_bounds?:{lower:Vector,upper:Vector}[]}` |
| smith | `{map:ModuleMap,left:ModuleMap,right:ModuleMap,diagonal:ModuleMap,transformed_rhs?:Vector,divisibility:Proposition[]}` |
| normalization | `{before:Ref,after:Ref,steps:Expression[]}` |
| gluing | `{local:Ref[],correction:Ref,global:Ref,rechecks:Proposition[]}` |
| completion_pair | `{fields:FactPointer[],first:Ref[],second:Ref[],first_result:Ref,second_result:Ref}` |
| completion_fibers | `{request:String,solutions:SolutionSet,fields:FactPointer[],cases:{values:Ref[],assignments:{subject:Ref,parameters:Ref[]}[][]}[]}` |
| separating_pair | `{domain:Ref,first:Ref,second:Ref,view_values:[Ref,Ref],law_values:[Ref,Ref]}` |

証拠の算術、全域性、再代入を核で再検査する。rank等のスカラーだけで反証を確定しない。
`rational_polyhedron` の非負結合は等式の各行を正・負の順に置き、その後ろに不等式の行を置いた座標で読む。
`empty` はその結合で左辺が零、右辺が負になる `contradiction` を持つ。
`unique` は元の全制約を満たす `point` と、元座標順の `coordinate_bounds` を持つ。
各座標について、非負結合からその座標だけに係数を持つ上下限を再構成し、点で両限が一致することを検査する。
`multiple` は全制約を満たす相異なる `point` と `second` を持つ。二点は非一意性の証拠で、全解は上記の交わりで表す。

linear_inconsistentは自由加群間の実際の表示系Bt=dに対する証拠。
annihilatorの座標をuとし、modulus省略時はuᵀB=0かつpairing=uᵀd≠0を検査する。
modulus=m>1指定時は整数系であり、uᵀBの全成分がm倍、pairing=uᵀdがm倍でないことを検査する。
例えば2t=1はu=1,m=2で反証する。商加群の問題は関係生成元を含む自由表示系へ移した導出も残す。
smithではleft/rightがunimodularでleft∘map∘right=diagonalを検査する。
rhsを扱う場合だけtransformed_rhsを持ち、これはleftによるrhsの像。
divisibilityは各対角行の係数が対応するtransformed_rhs成分を割るPropositionを行順に持つ。
零行では0がその成分を割る条件、すなわち成分=0を使う。rhsを扱わない場合はdivisibility=[]。
写像組立ての反例では、入力を指すleft/rightと、全Uで異なる実像の位置を区別する。
`AssemblyActionDifference={kind:"inclusion"|"restriction"|"generator",subject:FactPointer,
fact:FactPointer,left:FactPointer,right:FactPointer}` は、元correspondenceまたは生成操作subjectと、
最初に作用が異なるfactおよび両側の実像を保持する。inclusionのleft/rightはj_i∘μ_iとμ∘ι_i、
restrictionではρ_target∘μ_hat_iとμ_i∘ρ_source、generatorではμ∘eとμ(e)∘μの順とする。
`AssemblyOverlap={source:FactPointer,left_correspondence:FactPointer,right_correspondence:FactPointer,
left:FactPointer,right:FactPointer}` は、同じ共有類へ異なる像を指定した二つの原始対応を保持する。
これらは核が計算した反例の位置であり、新しい観測値や入力された証拠データではない。
`AssemblyLawTransport={source:AssemblyLawOccurrence,target?:AssemblyLawOccurrence}`。
`AssemblyLawOccurrence={assembly:ModelAssembly,object:ObjectComponent,law:LawInstance}`。
`LawParameterTransportFailure={position:Nat,source_type:Type,target_type:Type,source:Value[],target:Value[],
images:Json[],kind:"outside_target"|"collision"|"unreached",source_indices?:Nat[],target_index?:Nat}`。
`images` は始域順の候補像を表す診断用 JSON。例えば、キーが衝突して一部のキーが欠ける Map の候補像も、その対の列を保持する。
終域外では元値・終域の全値列を、衝突では同じ像を持つ二つの元値を、
未到達では終域値・像の列を `left` / `right` に示す。
設計選択付き組立てと修復状態の Law 移送の反例は `condition_detail` に具体的な失敗理由を保持する。
選択済み構成を使う移行の端点不一致は、欠けている側、実端点とその側の組立てを保持する。
局所対応が観測済みの単一参照を保存しない場合は、始域の参照を運んだ像と実際の終域参照を保持する。
組立てで共有 field の値が合わない場合、修復済みの側は `repaired` に元 `apply` と slot を保持する。
`left` と `right` は実際に比較した値、`facts` は原始観測の支持である。

原式の評価だけで確定した値・判断は、元の問い・型・適用状態・Scope・支持・反例を核で検査して返す。
未観測位置の理由が残る場合も、その確定に追加の補完評価を要求しない。
未束縛parameterのLaw族についても、元の量化域と族全体の判断を検査した回答を使う。
元の欠測理由と依存を保持し、適用状態が未決であることを成立判断と混同しない。
Termなどの同値な値に異なる構文表示がある場合も、認証済みの元の値を保ち、追加補完の代表値へ置き換えない。
通常値や成立・反証を全域補完から確定する場合には、以下の補完域と全caseの検査を行う。

未決回答には、元のEvaluation・claim・guard/body・partsを保持したまま、独立に認証した
completion_pairを回答の補助証拠として加えられる。元claimの証拠列は変更せず、追加分は同じ
元Request・宣言・固定束縛のwhole評価が、元入力へ拡張可能な二つの型付き代入で異なる場合に限る。
この代入は全域Domainのmemberではなく、全域coverageやfinite_exhaustionを表さない。
個別代入の認証はslotの型・値と元入力への同時拡張可能性を検査する。値域の有限性は要求せず、
Set<Text>の空集合や有限な要素集合も仮説として扱える。全域Domainの構築には従来の有限型と全coverageの検査を要求する。
補助対のSourceは元Expression・単独assignment・slot値への辺を保ち、全域Domainへの辺を持たない。
AnswerのScopeは元評価と補助証拠のScopeの和とし、元評価の理由を保持する。補助証拠自身は、
代入の合法性・slot発見に使った実根と採用した具体例（witness）の診断を保持する。仮説内だけで読んだ欠測は
元回答の観測要求へ加えない。neededは現在の実評価の未解決な依存と理由を完全に辿り、追加観測後の
再評価で新たな依存が現れ得る段階的な計画を返す。全補完を先行調査した最小・十分観測集合や、
元guard/bodyの全補完における追加の確定は主張しない。補完対が認証できない場合、確定値のための
全域補完検査は従来どおり必要である。

completion_pairは未知slotの型を保つ補完対、separating_pairは宣言済み候補域の二候補であり、
観測された反例と区別する。反証には元の名前・入力値・結果・source位置を保持する。
全域列挙で扱う参照を含まない有限型slotでは、元Expressionを補完域の起点にし、Domainのelementsを
slot一個ならその元型、二個以上なら元slot順の型付きTupleとして表示する。単一Tuple fieldは
全体で一slotとし、複数slotを束ねる外側Tupleと区別する。Unit/Bool/Fp、非再帰の有限Dataと
それらのTuple/Option/Setは元型の全値を保つ。Optionのnoneと空Setも各型の値であり、
欠測と区別する。各slotは元の欠測FactPointerとfield Sourceに接続し、同じslotの全出現は
同じ代入を読む。
補完内のfield値は元Law位置・owner・代入値への導出であり、観測Atomとして表示しない。
補完内Sourceのargumentsには元Expression・補完Domain・選択member・slot値を保持し、
Scope.domainはall_completionsとする。これらは新しい観測入力や確定した通常束縛ではない。
集約Evaluationのexpressionは起点Expression、argumentsは起点・Domain・全caseのwhole評価
（checkでは各caseの命題も）、part.childrenはwhole評価を保持する。未束縛Law parameterが
ある場合も、各caseで全LawInstance族を判断してから補完を集約する。
全caseが同じ既知値ならfinite_exhaustionのinstancesは各whole評価、checkedは補完域の件数となる。
補完対のfirst/secondはfields順の型付きslot値、first_result/second_resultはそのcaseのwhole評価を指す。
caseで異なる既知結果を持つviewは未決となり、Lawの反証と混同しない。全case違反のLawでは
各caseの実反例を保持し、補完外の単一観測反例を仮に生成しない。未完成の全検査証拠は出力しない。
具体的な二解による非一意性反証ではcounterexample.left/rightを異なる二つのAssignmentへ向け、
同じ候補域と各値型を保つ。両割当てのsolution_memberの成立証拠と、元parameterの等値に
対する不等の証拠をunique_solutionの反証とrepairの構成条件に保持する。
存在の具体例（witness）一つでは一意性を成立させない。全補完での一意性判断には次の証拠も使う。

- completion_fibersは有限な補完と候補の全検査を表す。requestは現在のrequests中の
  solveまたはrepairのIDで、solutionsはその問いの全解を表すSolutionSet nodeである。
  核は元の根・reading・Law・change・束縛・基準overridesとの対応を検査する。
  solutionsがblockedでも証明対象の識別だけに参照でき、未生成の値を読み取らない。
  問いのHandleと束縛が実際に解決済みであることを必要とする。前問の未生成objectや
  未解決の射影・束縛を、requestのIDから補完内で復活させない。
  fieldsは依存する未観測slotをFactPointerのcanonical順で一度ずつ含み、
  各valuesは同じ順の原始型の具体値Refである。casesは型・原始参照条件と整合する
  全補完のfieldsへの射影を重複なく尽くす。入力の補完集合とcasesは非空でなければならない。
  核は各caseで同じ解決済みの問い・原始根・Law束縛・基準overridesから候補族を再生成する。
  各assignmentsは、そのcaseで生成したinstance族の全subjectを一度ずつ含む表の族であり、
  各行のparametersは元changeの宣言順・束縛後の型に従う。identityでは内側の表は空。
  各表はguardと全要求を満たす元割当てで、割当ての等値による重複を含めず、全解を尽くす。
  未観測ownerによってinstance族が変わる場合、subjectの集合はcase間で異なってよい。
  核が各caseの候補域を全検査し、表の完全性と、fields外の未知slotが結果に影響しないことを確認する。
  全caseでassignmentsが非空ならinhabitedは成立、全caseで空なら反証。
  全caseでassignmentsが一元ならunique_solutionは成立、全caseで件数が一以外なら反証。
  各命題の真偽が補完で異なればその命題は未決とする。
  これらは補完内の証拠値であり、観測値や通常のArchitecture・CandidateSpace・Assignment・
  SolutionSetの確定値として扱わない。証拠内部の表を公開射影へ出さない。
  Repair/objectには全補完で同じ元割当てと更新値の確定を別に要する。
対象族・Configurationを確定できたArchitectureで、有限の値slotが未観測かつ候補の状態値または
Law判定に必要な場合も、核は上記の補完表を生成し、
各補完の元Assignment全体と存在・一意性を再検査する。補完で新たに必要となった有限slotを
依存へ加え、全caseの判定が完了するまで補完表を再生成する。
全caseで同じ候補・更新値・Law判定の表が得られた場合は、その確定表から通常の
CandidateSpace・SolutionSet・Repair/objectを構成する。元入力の欠測slotを観測済みにしない。
solveのoutputs.propositionは補完全体での存在判断を保持する。具体的なCandidateSpaceや
SolutionSetの値が欠測に依存する場合は、回答全体とsolution_setのconstructibleをundeterminedとし、
元slotのmissing_observationを返す。確定した存在命題を未決へ戻さず、表示用の補完値を
通常の状態値やAssignmentにしない。全補完で空解なら通常のrefutedとして返す。
有限owner補完で対象族が変わる場合も、追加で読む有限値slotを同じ補完表へ含める。
補完によって具体的な候補域や修復対象が変わることは不足情報として保持し、実行失敗にしない。
repairも存在・一意性の確定と具体的な更新値の確定を区別し、後者が欠測に依存すれば
Repair/objectを生成せず不足位置を保持する。neededと後続の未生成値依存はその元理由を使う。

- アフィンの証拠では、全補完ωで元の全解が
  `ρ_ω({t | Bt=d(ω)})`、`ρ_ω(t)=p0(ω)+Pt` と一致し、BとPが固定された正確な
  整数ModuleMapであることを原式の正規化から検査する。
  既知のVector vについて、linear_solutionでBv=0を検査し、
  counterexample.left/rightを同じ元parameter Module上のPvと零Vectorに向けてPv≠0を示せば、
  各fiberは空か複数となりunique_solutionを反証できる。この場合の反例の二辺はVectorである。
  inhabitedは別に判定し、存在が未決のまま「複数解が存在する」とは結論しない。
  一意性の成立には、smithでker Bを尽くす生成元を確認し、全生成元kiについて
  linear_solution等でPki=0を検査し、全補完でのinhabited成立も要求する。
  これらの行列・Vector・正規化の導出をevidenceとargumentsで保持する。
  具体的なd(ω)やAssignmentが未知でも、同次核の証拠の値は全て既知でなければならない。
  d(ω)が独立な未知整数hのアフィン式d0+Dhなら、同じSmith変換後のd0とDの全列について、
  各対角成分の整除と零行条件を検査すれば全hでの可解性を確認できる。
  各具体列へのsmith証拠と、原式からこの式へのnormalizationを保持する。
  未確定な右辺をsmith.transformed_rhsへ入れず、B/Pが補完で変わる場合にこの規則を使わない。

補完に依存する具体例（witness）を確定値として仮に生成しない。具体的な全検査または対応する正確な記号計算で
判断を確認できなければ、元のmissing/unsupported理由を保持する。

| IssueCode | 必須のdetailsと意味 |
| --- | --- |
| missing_observation | `{}`。missingにslot、dependenciesに依存式を要求 |
| unobserved | SHIGURE 問いの未観測座標依存。`details` に [§8 の `SilenceReason`](#8-shigure-の型付き結果shigureoutcome) を保持 |
| visibility_insufficient | `{locals:QName[],coordinates:Ref[]}`。原始値の欠測と別 |
| inconsistent_observation | `{}`。型・参照を満たす補完が存在しない提示。SHIGURE 変換検査エラー（`Origin.kind` 省略・曖昧な subject 解決・IR 変換不整合等）では `request` を付し `location` を省略して exit 65 で返す |
| unsupported_algorithm | 通常問いは `{question:QuestionKind,operand_types:Type[],method:String}`。SHIGURE 問いは [§8 の `SilenceReason`](#8-shigure-の型付き結果shigureoutcome) |
| resource_limit_exceeded | `--shigure-limit` 全 6 カテゴリ 50 キーのいずれかの上限超過。exit `2`・`status: "partial"`・回答 `status: "undetermined"` とし、`details` に [§8 の `SilenceReason`](#8-shigure-の型付き結果shigureoutcome)（`limit_name` / `limit` / `observed` / `hint`）を保持 |
| condition_failed | `{condition:Ref,construction:Construction}`。構成条件が反証された |
| dependency_blocked | `{request:String}`。dependenciesと元理由を推移的に保持 |
| cancelled | `{signal:"SIGINT"\|"SIGTERM"}` または `{reason:"timeout"}`（`--timeout` 超過、exit `124`） |
| syntax, duplicate_key, duplicate_id, duplicate_fact, type, reference, cycle | typeは`{expected:Type,actual:Type}`。referenceは語彙bindingのnamespace未登録の場合に下記のavailable形式、それ以外は`{}`。入力の位置を必須（ただし SHIGURE 変換時の参照解決エラーでは `request` を付し `location` を省略）。`reference` エラー時は類似識別子候補がある場合に任意欄 `suggestions: String[]`（最大 3 件）・`hint: String` を補う場合がある |
| vocabulary_mismatch | digest不一致は`{namespace:String,version:String,found_digest:Digest,expected_digest:Digest}`。binding自体がない場合はfound_digestを省略。指定version未登録は`{namespace:String,version:String,available:{namespace:String,version:String}[]}`。入力の位置を必須。`archsig digest` 等による再計算案内として任意欄 `hint: String` を補う場合がある |
| unsupported_version | `{found_format:String,found_semantics?:String}` |
| usage | `{argument:String}`（SHIGURE 問い種別・宣言名・snapshot の類似候補や問い引数案内がある場合は任意欄 `suggestions: String[]` / `hint: String` を含む） |
| io | `{operation:"read"\|"create"\|"write"\|"flush"\|"rename",path:String}` |
| internal | `{operation:String}`（またはパニック捕捉時 `{operation:String,panic_message:String,panic_location:String}`）。内部障害が起きた処理名を英語で示す |

語彙診断のexpected_digestは、指定されたAtom定義から計算したdigestである。
bindingが指定するnamespace/versionがない場合はexpected_digestを返さず、availableにAtom定義内のnamespace/versionをnamespace順で示す。
Law、ArchMap、Atom定義のdependencyで同じ欄を使い、messageにも修正先のdigestまたは利用可能な組を示す。
bindingや入力ファイルを自動で書き換えない。

構成条件が未決なら、その条件のmissing/visibility/unsupported/dependency理由を伝播する。
cycleがCLIの問いの依存による場合だけ、locationを省略し、循環に属する問いごとにrequestを必須とする。
その依存辺は内部requestsのdependenciesで保持し、標準出力では[実行 §2](execution.md#2-問いの構文と参照)の説明を返す。
Atom 定義と Law の循環は該当入力の location を持つ。
数学の適用条件を作り検査する責務を外部の追加定理要求へ置き換えない。
不正入力は意味計算前に拒否する。提示は正しいがLawが偽である場合は入力エラーにしない。
型構成前でexpected/actualを表せない不正表記はsyntaxを使う。
issues/reasonsはcode、location.input、pointerまたはspan開始、requestの辞書順に並べる。
同じ原因を再掲する場合も依存元の位置を残す。messageの自然文を機械の分岐に使わない。

## 7. 保存を省略したrunの反証要約

`--out` を省略した `archsig.summary/1` では、refuted回答の既存反例を
`counterexamples` に値として表示し、`counterexamples_total` に反例の総数を記す。
表示は既存の反例順で先頭3件まで。反例がない回答には両欄を付けない。
established・undetermined回答の表示と、`--out` 指定時のresult.jsonの形は維持する。

各反例は `bindings`（nameと型付きvalue）、型付きの `left` / `right`、
`facts`（snapshot/subjectと存在するfield/atom）を持つ。
`bindings` と `facts` はそれぞれ先頭3件までで、実際の総数を
`bindings_total` / `facts_total` に記す。ノード参照と導出過程は表示しない。
左右値が直接のLaw比較に対応するguardなしの反例では、比較演算子を `operator` に付ける。
`separating_pair` は kindと候補値の `first` / `second`、Law値の `left` / `right` を示す。
そこに保存されていないbindings/factsを空欄として補わない。

値は既存の短い型付き表示を使い、JSON表示が256 byteを超える値は `value_bytes` のみで大きさを示す。
型を含む短い表示自体が512 byteを超える場合は `summary_bytes` のみを示す。
束縛名とAtom位置の各識別子が256 byteを超える場合は、その欄の代わりに
`name_bytes` / `snapshot_bytes` / `subject_bytes` / `field_bytes` / `atom_bytes` で元のbyte数を示す。

## 8. SHIGURE の型付き結果（`ShigureOutcome`）

`shigure_preservation`・`shigure_solve`・`shigure_interaction`・`shigure_diagram`・`shigure_path`・`shigure_transfer`・`shigure_robustness`・`shigure_chevalley`・`shigure_observations`・`shigure_lift`・`shigure_artin`・`shigure_diagnostics`・`shigure_atlas`・`shigure_occurrence`・`shigure_partial`・`shigure_revision`・`shigure_multisource`・`shigure_visibility`・`shigure_repair_obs`・`shigure_migration_plan`・`shigure_safe_scheme`・`shigure_multi_lift`・`shigure_open_repair`・`shigure_hankel_realization`・`shigure_integer_obstruction` の回答は、
標準出力の `archsig.summary/1` では `answers[].outputs.shigure` に直接保持し、
`--out` 保存時の `archsig.result/4` では `type: "ShigureOutcome"` の `SavedNode`（`answers[].outputs.shigure = {"node": ...}`、
`scope.domain = "shigure_presentation"`）として保存する。ここでも `null` は出力せず、省略可能な欄は値があるときだけ出力する。
なお、標準出力は `--detail full` を明示しない限り既定 `--detail concise` として、`residual_ideal`（件数 `residual_ideal_count` へ置換）、通過済み `applicability`（`passed_applicability_count` へ集計）、`*_verified` / `verified`・`empty_witness.cofactors`・`cofactors`・`syzygy_generators`・`reevaluation`、および全 `provenance`（先頭由来 ID 群 `origin_ids` へ要約）を省略し、長大配列・文字列を上限制限したうえで `omitted_fields` と `detail_hint` を付与する（`--detail full` および `--out` の `result.json` は下表の全量 `ShigureOutcome` を保持する）。

```text
ShigurePointDomain = "algebraic_closure" | "universal_ring" | "Q_points" | "Z_points"
                   | ["Fp_points", DecimalPrime]
MorphismDirection  = "state_map" | "time_order"
EmptyWitness       = { generators: String[], cofactors: String[], verified: Bool }

ShigureOutcome = {
  verdict: "established" | "refuted" | "undetermined",
  coeff_domain: "Z" | "Q" | ["Fp", DecimalPrime],
  point_domain: ShigurePointDomain,
  applicability: ApplicabilityCheck[],
  provenance: { origins: ShigureOriginRef[], clauses: String[] },
  residual_ideal: String[],
  result_kind: "mathematical_computation",
  silence_reason?: SilenceReason,
  empty_witness?: EmptyWitness,
  restored?: {
    parameter_assignments: { [Name]: String },
    free_parameters: String[],
    operations: { [OpName]: { [CoordName]: String } },
    state_laws: { [PhaseName]: String[] },
    state_comparisons: { [PhaseName]: { [CoordName]: String } },
    word_translation: { [OpName]: String[] },
    reevaluation: ReevalCheck
  },
  interaction?: {
    parameters: String[],
    minimal_failing_subsets: String[][],
    min_interacting_variables?: Nat,
    max_vanishing_subset_size?: Nat
  },
  diagram?: DiagramOutcomeDetail,
  path?: PathOutcomeDetail,
  transfer?: TransferOutcomeDetail,
  robustness?: RobustnessOutcomeDetail,
  chevalley?: ChevalleyOutcomeDetail,
  observations?: ObservationOutcomeDetail,
  lift?: LiftOutcomeDetail,
  artin?: ArtinOutcomeDetail,
  diagnostics?: DiagnosticsOutcomeDetail,
  atlas?: AtlasOutcomeDetail,
  occurrence?: OccurrenceOutcomeDetail,
  partial?: PartialOutcomeDetail,
  revision?: RevisionOutcomeDetail,
  multisource?: MultisourceOutcomeDetail,
  repair_obs?: {
    adaptive?: {
      candidate_count: Nat, query_count: Nat, distinguishable: Bool,
      indistinguishable_pair?: { first_candidate: String, first_output: String, second_candidate: String, second_output: String },
      static_optimal_cost?: String, static_optimal_sets: String[][],
      adaptive_optimal_cost?: String, tree?: Json, tree_verified: Bool, dp_states_visited: Nat
    },
    conservation?: { complex_condition_verified: Bool, scopes: Json[] },
    integer_sufficiency?: {
      empty_family: Bool, all_unsolvable: Bool, snf_diagonals: String[],
      cokernel_torsion: String[], cokernel_free_rank: Nat,
      free_obstruction_vanishes_on_family: Bool,
      finite_residue_sufficient_for_decidability: Bool,
      decidability_sufficient: Bool, decidability_refutation?: Json,
      concrete_output_sufficient: Bool, concrete_output_refutation?: Json,
      snf_verified: Bool
    },
    overwrite_pareto?: {
      mode: "fixed_overwrite" | "choose_within_scope",
      linear_invertibility_verified: Bool, face_linear_compatibility_verified: Bool,
      monotonicity_verified: Bool, scope_evaluations: Json[],
      pareto_front: { scope_id: String, scope_cost: String, min_observation_cost: String, optimal_query_set: String[], supported_by_positive_weights: Bool }[],
      has_sufficient_pair: Bool, weighted_minima: Json[], comparisons: Json[]
    }
  },
  migration_plan?: {
    task_name: String,
    named_bridges?: {
      vertex_count: Nat, edge_count: Nat, max_width?: Nat, bridge_budget?: Nat,
      min_peak_bridges?: Nat, optimal_stages: Json[], feasible_within_budget?: Bool,
      min_required_width?: Nat, fixed_stages_peak?: Nat, fixed_stage_entries: Json[],
      reeval_verified: Bool
    },
    state_graph?: {
      state_count: Nat, filtered_edge_count: Nat, reachable: Bool,
      min_peak_resource?: Nat, min_total_cost?: String,
      witness_path_states: String[], witness_path_edges: String[],
      distances_from_start: { [StateId]: String }, distances_to_goal: { [StateId]: String },
      optimal_word_graph?: {
        states: String[],
        edges: { edge_id: String, from: String, to: String, cost: String, width: Nat }[],
        has_zero_cost_cycles: Bool,
        zero_cost_cycle_edges: String[]
      },
      reeval_verified: Bool
    },
    tree_groupoid?: {
      steps: Nat, bag_count: Nat, empty_family: Bool, min_total_cost?: String,
      optimal_objects: Json[],
      groupoid?: {
        object_count: Nat, morphism_count: Nat,
        isomorphism_class_count: Nat, automorphism_counts: Nat[],
        morphisms: {
          source_object_index: Nat, target_object_index: Nat,
          components: String[], inverse_components: String[], is_identity: Bool
        }[],
        compositions: { left_index: Nat, right_index: Nat, composite_index: Nat }[],
        cost_invariance_verified?: Bool, groupoid_verified: Bool
      },
      reeval_verified: Bool
    }
  },
  visibility?: {
    mode: "finite_table" | "affine",
    initial_locally_visible: Bool,
    initial_shared_faithful: Bool,
    patches: {
      patch_id: String,
      locally_visible: Bool,
      ambient_z_extension_exists?: Bool,
      image_factorization?: {
        ambient_linear?: String[][], offset: String[],
        formula_rows: String[], table_map?: { readout: String[], eval: String[] }[],
        verified: Bool
      },
      visibility_counterexample?: {
        patch_id: String, first_label: String, first_point: String[],
        second_label: String, second_point: String[],
        shared_readout_values: String[], first_eval: String[], second_eval: String[],
        verified: Bool
      },
      local_solution_empty: Bool
    }[],
    empty_local_solution_patches: String[],
    false_match_counterexample?: {
      local_selections: { [PatchId]: String[] },
      row_ids?: { [PatchId]: String },
      mismatched_coord: String,
      left_patch: String, left_value: String,
      right_patch: String, right_value: String,
      verified: Bool
    },
    completion_exists: Bool,
    minimal_completions: String[][],
    min_cost_completions: { candidates: String[], total_cost: String }[],
    unresolved_counterexample?: { kind: "visibility" | "false_match", detail: Json },
    reevaluation: ReevalCheck
  },
  safe_scheme?: SafeSchemeOutcomeDetail,
  multi_lift?: MultiLiftOutcomeDetail,
  open_repair?: OpenRepairOutcomeDetail,
  hankel_realization?: HankelOutcomeDetail,
  integer_obstruction?: IntObsOutcomeDetail
}

SafeSchemeOutcomeDetail = {
  stabilizing_word_length: Nat,
  ideal_generators: String[],
  groebner_basis: String[],
  non_reduced_preserved: Bool,
  scheme_is_empty: Bool,
  empty_witness?: EmptyWitness,
  closure_identities: {
    op_name: String, generator_idx: Nat, generator_poly: String,
    pulled_back_poly: String, cofactors: String[], basis_generators: String[], verified: Bool
  }[],
  initial_state_results: {
    id: String, safe_for_all_words: Bool, initial_laws_satisfied: Bool,
    counterexample_word?: String[], violating_law?: String,
    reached_state?: { [Var]: String }, residual_value?: String, verified: Bool
  }[],
  dual_state_results: {
    id: String, safe_for_all_words: Bool, initial_laws_satisfied: Bool,
    counterexample_word?: String[], violating_law?: String,
    reached_state?: { [Var]: [String, String] },
    residual_const?: String, residual_eps?: String, verified: Bool
  }[],
  reevaluation: ReevalCheck
}

MultiLiftOutcomeDetail = {
  triple_lift?: {
    base_point_valid: Bool,
    base_point_residuals: String[],
    tangent_dim: Nat,
    cotangent_dual_dim: Nat,
    obstruction_space_dim: Nat,
    all_directions_tangent: Bool,
    non_tangent_directions: String[],
    single_param_order2: {
      dir_id: String, order2_liftable: Bool, quadratic_residual: String[],
      correction_w?: String[], verified: Bool
    }[],
    pair_results: {
      first: String, second: String, mixed_obstruction_zero: Bool,
      b_vector: String[], pair_correction?: String[],
      cokernel_certificate?: String[], verified: Bool
    }[],
    triple_results: {
      first: String, second: String, third: String,
      all_pairs_liftable: Bool, triple_lift_exists: Bool,
      r_w_vector: String[], indeterminacy_dim: Nat, quotient_obstruction_dim: Nat,
      direct_fixed_pair_liftable: Bool,
      adjusted_w_12?: String[], adjusted_w_13?: String[], adjusted_w_23?: String[],
      cubic_correction_z?: String[], quotient_certificate?: String[],
      r3_verified: Bool
    }[],
    reevaluation: ReevalCheck
  },
  nonabelian_overlap?: {
    group_order: Nat,
    group_is_abelian: Bool,
    effective_descent_assumed: Bool,
    compatibility_verified: Bool,
    compatibility_violations: String[],
    cocycle_values: { i: String, j: String, k: String, value: String }[],
    gluing_correction_exists: Bool,
    solution_count: Nat,
    sample_corrections: {
      pair_assignments: { i: String, j: String, elem: String }[],
      verified: Bool
    }[],
    groupoid_equivalence_classes?: Nat,
    abelian_cech_coincides?: Bool,
    reevaluation: ReevalCheck
  },
  future_req?: {
    base_ring_contrast?: String,
    smooth_chart_applicability_note: String,
    candidates: {
      id: String, base_point_valid: Bool, base_point_residuals: String[],
      rank_jz: Nat, torsor_dim: Nat, coker_jz_dim: Nat,
      ker_jz_basis: String[][],
      requirement_lifts: {
        req_id: String, jt_tau_vector: String[], liftable: Bool,
        solution_u?: String[], cokernel_certificate?: String[], verified: Bool
      }[],
      relative_dim_s: Nat, total_minors_checked: Nat,
      smooth_chart_exists: Bool,
      nonzero_minors: {
        eq_indices: Nat[], pivot_vars: String[], free_vars: String[], determinant: String
      }[],
      theory_comparisons: {
        name: String, old_tangent_dim: Nat, new_tangent_dim: Nat,
        tangent_map_surjective: Bool, lost_tangent_directions: String[][],
        old_obstruction_dim: Nat, new_obstruction_dim: Nat,
        first_order_invariants_match: Bool, ideals_globally_equal: Bool,
        presentation_equivalent?: Bool
      }[]
    }[],
    reevaluation: ReevalCheck
  }
}

OpenRepairOutcomeDetail = {
  closed_impossibility?: {
    impossibility_confirmed: Bool,
    permission_inclusion_satisfied: Bool,
    non_fixed_face_count: Nat,
    allowed_edge_count: Nat,
    dual_functional?: { [FaceName]: String[] },
    dual_pairing?: String,
    local_repair?: { [EdgeName]: String[] },
    ambient_pullback_verified?: Bool,
    reevaluation: ReevalCheck
  },
  internal_replace?: {
    closed_cover_valid: Bool,
    boundary_counterexample?: {
      leaked_external_vars: String[],
      violating_laws: String[],
      detail: String
    },
    all_shared_relations_equal: Bool,
    scope_results: {
      scope: String,
      shared_relation_equal: Bool,
      before_empty: Bool,
      after_empty: Bool,
      before_shared_dim?: Nat,
      after_shared_dim?: Nat,
      pinning_counterexample?: {
        side_realizable: "before_only" | "after_only",
        point: { [Var]: String }
      }
    }[],
    subdivision_verified?: Bool,
    strict_iso_verified?: Bool,
    groupoid_equivalent?: Bool,
    witness_detail?: String,
    reevaluation: ReevalCheck
  }
}

HankelOutcomeDetail = {
  minimality?: {
    all_minimal: Bool,
    word_bound_d: Nat,
    per_sort: HankelSortMinimalityEntry[]
  },
  synthesis?: {
    condition1_satisfied: Bool,
    condition2_satisfied: Bool,
    condition3_satisfied: Bool,
    condition1_failures: String[],
    condition2_failures: String[],
    condition3_failures: String[],
    reconstructed_sorts: {
      sort: String, hankel_rank: Nat, snf_diagonals: String[],
      input_matrix: String[][], output_matrix: String[][]
    }[],
    reconstructed_ops: {
      op: String, src: String, dst: String, matrix: String[][]
    }[],
    table_entries_checked: Nat,
    reevaluation: ReevalCheck
  },
  comparison?: {
    left_minimal: Bool,
    right_minimal: Bool,
    left_minimality: HankelSortMinimalityEntry[],
    right_minimality: HankelSortMinimalityEntry[],
    word_bound_2n_minus_1: Nat,
    agrees_up_to_length: Nat,
    isomorphic: Bool,
    isomorphisms: {
      sort: String, phi_matrix: String[][], phi_inv_matrix: String[][]
    }[],
    shortest_separating_word?: {
      path: String[], src: String, dst: String, length: Nat,
      left_value: String[][], right_value: String[][]
    },
    reevaluation: ReevalCheck
  }
}
HankelSortMinimalityEntry = {
  sort: String,
  state_dim: Nat,
  reachability_rank: Nat,
  reachability_surjective: Bool,
  reachability_cokernel_torsion: String[],
  observability_rank: Nat,
  observability_injective: Bool,
  dual_observability_surjective: Bool,
  observability_cokernel_torsion: String[]
}

IntObsOutcomeDetail = {
  task_name: String,
  repair_check?: IntObsRepairCheckDetail,
  zero_reflection?: IntObsZeroReflectionDetail,
  period_bound?: IntObsPeriodBoundDetail,
  all_reeval_verified: Bool
}
IntObsRepairCheckDetail = {
  degree: Nat, rank: Nat, g_n: String,
  characteristic_poly: String[], q_poly: String[],
  harmonic_projection: String[], harmonic_norm_sq: String,
  rational_repair?: String[],
  prime_power_checks: {
    prime: String, exponent: Nat, modulus: String,
    solvable: Bool, solution_mod_p_alpha?: String[], residue_verified: Bool
  }[],
  crt_solution?: String[], integer_repair?: String[],
  snf_solvable: Bool, crt_agrees_with_snf: Bool, reeval_verified: Bool
}
IntObsZeroReflectionDetail = {
  degree: Nat,
  map_matrix: String[][], cone_matrix: String[][], cone_kernel_basis: String[][],
  zero_reflecting: Bool,
  non_reflection_witness?: {
    cocycle_z: String[], coboundary_b: String[],
    c_cocycle_verified: Bool, cone_relation_verified: Bool, not_coboundary_verified: Bool
  },
  reeval_verified: Bool
}
IntObsPeriodBoundDetail = {
  degree: Nat, betti_number: Nat,
  torsion_invariants: String[], torsion_order: String,
  cycle_basis: String[][], max_cycle_norm_sq: String,
  period_lower_bound_sq?: String, harmonic_norm_sq?: String,
  cocycle_pairings: String[], lower_bound_satisfied?: Bool,
  alternating_product_lhs: String, alternating_product_rhs: String,
  alternating_product_verified: Bool,
  degree_invariants: {
    degree: Nat, dim: Nat, rank_out: Nat,
    eta_k: String, laplacian_det_prime: String, product_formula_verified: Bool,
    torsion_invariants: String[], torsion_order: String,
    harmonic_regulator_sq?: String, g_k_divisibility_verified?: Bool
  }[],
  reeval_verified: Bool
}

ReevalCheck = {
  checked: Bool, matched: Bool, detail: String,
  scope: "mathematical_model_reevaluation"
}

DiagramOutcomeDetail = {
  direction: MorphismDirection,
  commutativity_residuals: { [RelName]: String[] },
  structural_mismatches?: { [Key]: String },
  restored_diagram?: RestoredDiagram
}

RestoredDiagram = {
  parameter_assignments: { [Name]: String },
  free_parameters: String[],
  vertices: {
    name: String, is_fixed: Bool,
    operations: { [OpName]: { [CoordName]: String } },
    state_laws: { [PhaseName]: String[] }
  }[],
  edges: {
    name: String, source: String, target: String, is_fixed: Bool,
    state_comparisons: { [PhaseName]: { [CoordName]: String } },
    word_translation: { [OpName]: String[] }
  }[],
  reevaluation: ReevalCheck
}

PathOutcomeDetail = {
  path_kind: "fixed_protocol_change_path" | "enlarged_protocol_execution_path",
  direction: MorphismDirection,
  query_mode: "find" | "concatenate" | "subdivide",
  length?: Nat,
  protocol_preservation_verified?: Bool,
  valid_paths: {
    steps: String[],
    intermediate_vertices: String[],
    parameter_assignments: { [Name]: String },
    free_parameters: String[],
    step_states: { [Param | CoordName]: String }[],
    composite_state_comparisons: { [PhaseName]: { [CoordName]: String } },
    composite_word_translation: { [OpName | "sequence"]: String[] },
    composite_is_one_step?: Bool,
    reevaluation: ReevalCheck
  }[],
  rejected_candidates: {
    steps: String[],
    failed_step: Nat,
    intermediate_state: { [Param | CoordName]: String },
    residuals: String[],
    reason: String
  }[]
}

TransferOutcomeDetail = {
  domain_relation: "full_isomorphic" | "proper_subdomain" | "empty",
  composed_domain_equations: String[],
  step_diagnostics: {
    step_name: String,
    source_phase: String,
    target_phase: String,
    target_law_residuals: String[],
    lift_residuals: String[]
  }[],
  restored_transfer?: {
    parameter_assignments: { [Name]: String },
    free_parameters: String[],
    step_lifts: { step_name: String, map: { [CoordName]: String } }[],
    composed_lift: { [CoordName]: String },
    composed_state_comparison: { [PhaseName]: { [CoordName]: String } },
    composed_word_translation: { [OpName]: String[] },
    reevaluation: ReevalCheck
  },
  word_checks: {
    word_name: String,
    new_word: String[],
    translated_old_word: String[],
    common_domain_equations: String[],
    domain_nonempty: Bool,
    state_commutativity_matched: Bool,
    observation_preserved: Bool,
    detail: String
  }[],
  old_word_lifts: {
    check_name: String,
    target_old_word: String[],
    lift_found: Bool,
    lifted_new_word?: String[],
    common_domain_equations: String[],
    detail: String
  }[]
}

RealizationWitness = {
  member_id?: String,
  assignments: { [Name]: String },
  is_raw_candidate: Bool,
  origin: ShigureOriginRef
}

RestoredCompletionWitness = {
  witness_assignments: { [Name]: String },
  restored_artifact?: {
    parameter_assignments: { [Name]: String },
    free_parameters: String[],
    operations: { [OpName]: { [CoordName]: String } },
    state_laws: { [PhaseName]: String[] },
    state_comparisons: { [PhaseName]: { [CoordName]: String } },
    word_translation: { [OpName]: String[] },
    reevaluation: ReevalCheck
  },
  reevaluation: ReevalCheck
}

PairEvaluationWitness = {
  realization: RealizationWitness,
  candidate_id?: String,
  candidate_assignments: { [Name]: String },
  passed: Bool,
  legal_execution_exists?: Bool,
  residuals: String[],
  empty_witness?: EmptyWitness,
  restored_completion?: RestoredCompletionWitness
}

UniversalRingStabilityResult = {
  evaluated: Bool,
  stable?: Bool,
  inhabited_stable?: Bool,
  counterexample_ring?: String,
  counterexample_point: { [Name]: String },
  counterexample_residuals: String[],
  dual_number_counterexample?: {
    ring_description: String,
    assignments: { [Name]: String },
    nonzero_residuals: String[]
  },
  silence_reason?: SilenceReason
}

RobustnessOutcomeDetail = {
  goodness_kind: "direct" | "existential",
  fiber_non_empty: {
    non_empty: Bool,
    status: String,
    witness?: RealizationWitness,
    empty_witness?: EmptyWitness
  },
  valid_designated?: {
    candidate_id?: String,
    candidate_assignments: { [Name]: String },
    satisfied: Bool,
    vacuously_true_empty_fiber: Bool,
    supporting_witnesses: PairEvaluationWitness[],
    counterexample?: PairEvaluationWitness
  },
  pointwise?: {
    satisfied: Bool,
    vacuously_true_empty_fiber: Bool,
    witnesses: PairEvaluationWitness[],
    counterexample?: RealizationWitness
  },
  common_candidate?: {
    satisfied: Bool,
    vacuously_true_empty_fiber: Bool,
    candidate_id?: String,
    candidate_assignments?: { [Name]: String },
    witnesses: PairEvaluationWitness[],
    counterexample_witnesses: PairEvaluationWitness[],
    counterexample_detail?: String
  },
  universal_ring?: UniversalRingStabilityResult,
  reading_comparison?: {
    name: String,
    coarse_b: String[],
    fine_b: String[],
    commutativity_verified: Bool,
    coarse_robust: Bool,
    fine_robust: Bool,
    coarse_implies_fine_preserved: Bool,
    reverse_implication_not_claimed: Bool,
    fine_only_counterexample?: PairEvaluationWitness,
    raw_candidate_evaluations: {
      member_id: String,
      origin: ShigureOriginRef,
      q_value: String[],
      passed: Bool,
      legal_execution_exists?: Bool,
      residuals: String[]
    }[]
  }
}

ChevalleyRegionSummary = {
  is_empty: Bool,
  strata: { equations: String[], invertibles: String[] }[]
}

ChevalleyOutcomeDetail = {
  goodness_kind: "direct" | "existential",
  point_domain: ShigurePointDomain,
  effective_image_e?: ChevalleyRegionSummary,
  p_plus: ChevalleyRegionSummary,
  p_minus: ChevalleyRegionSummary,
  robust_all_pass: ChevalleyRegionSummary,
  all_fail: ChevalleyRegionSummary,
  mixed: ChevalleyRegionSummary,
  empty_realizations: ChevalleyRegionSummary,
  designated_candidate_class?: String,
  mixed_witness_pair?: {
    candidate_id?: String,
    candidate_assignments: { [Name]: String },
    pass_witness: PairEvaluationWitness,
    fail_witness: PairEvaluationWitness
  },
  rational_fiber_probes: {
    probe_name: String,
    u_assignments: { [Name]: String },
    c_assignments: { [Name]: String },
    verdict: "established" | "refuted" | "undetermined",
    detail: String,
    rational_witness?: { [Name]: String },
    silence_reason?: SilenceReason
  }[],
  global_regular_section?: {
    checked: Bool,
    exists?: Bool,
    obstruction_detail?: String,
    silence_reason?: SilenceReason
  },
  universal_ring_contrast?: UniversalRingStabilityResult
}

DistinguishingPairSummary = {
  u_pass: RealizationWitness,
  u_fail: RealizationWitness,
  candidate_id?: String,
  candidate_assignments: { [Name]: String },
  separating_observations: String[]
}

ObservationOutcomeDetail = {
  sufficient: Bool,
  distinguishing_pair_count: Nat,
  distinguishing_pairs: DistinguishingPairSummary[],
  insufficiency_witness?: {
    pair: DistinguishingPairSummary,
    identical_observation_values: { [ObsId]: String[] }
  },
  minimal_sufficient_sets: {
    observations: String[],
    total_cost?: String,
    removal_counterexamples: {
      removed_observation: String,
      unseparated_pair: DistinguishingPairSummary
    }[]
  }[],
  cost_ranked_sets: { rank: Nat, observations: String[], total_cost: String }[],
  law_readout_comparison?: {
    readout_name: String,
    coarse_adequate_for_law_readout: Bool,
    coarse_adequate_for_decision: Bool,
    detail: String
  }
}

LiftOutcomeDetail = {
  coeff_ring: String, r_base: String, r_prime: String,
  kernel_dim: Nat, square_zero_verified: Bool, base_point_lawful: Bool,
  syzygy_generators: String[][],
  syzygy_identity_verified: Bool,
  complex_d1_d0_zero_verified: Bool,
  residual_cocycle_verified: Bool,
  residual_in_m: String[],
  h0_dim: Nat, h1_dim: Nat, h0_basis: String[][],
  obstruction_class_coords: String[],
  obstruction_is_zero: Bool, lift_exists: Bool,
  restored_lift?: { [VarName]: String },
  reevaluation?: ReevalCheck,
  raw_cech_comparison?: {
    h0_t_raw_dim: Nat, h1_t_raw_dim: Nat, h1_d_dim: Nat,
    kernel_map_exact_verified: Bool, differs_from_full_syzygy: Bool
  },
  relative_cone?: {
    h0_fu_dim: Nat, h1_fu_dim: Nat,
    relative_obstruction_coords: String[],
    relative_obstruction_is_zero: Bool, relative_lift_exists: Bool,
    restored_relative_lift?: { [VarName]: String },
    reevaluation?: ReevalCheck,
    raw_read_diff_value?: String,
    raw_read_diff_signed_match?: Bool
  },
  declaration_cover?: {
    support_closed: Bool, unclosed_observations: String[],
    two_context_cech_diff?: { [VarName]: String },
    matches_relative_obstruction?: Bool
  },
  affine_repair?: {
    finite_displacement: Bool, allowed_vars: String[],
    repair_exists: Bool,
    particular_delta?: { [VarName]: String },
    torsor_basis: { [VarName]: String }[],
    reevaluation?: ReevalCheck
  },
  redundant_comparison?: {
    ref_h0_dim: Nat, ref_h1_dim: Nat, ref_obstruction_is_zero: Bool,
    h0_matches: Bool, h1_matches: Bool, obstruction_matches: Bool
  },
  etale_descent?: {
    cover_equation: String, degree: Nat,
    is_finite_etale: Bool, derivative_unit_verified: Bool,
    cocycle_group: String, cocycle_verified: Bool,
    local_selection_exists_on_cover: Bool,
    global_regular_section_exists: Bool,
    nonexistence_reason: String
  }
}

ArtinNu = Nat | "infinity"

ArtinOutcomeDetail = {
  test_ring_family: String,
  is_free_observation_chart: Bool,
  eliminated_residuals: String[],
  syntactic_degree_bound?: Nat,
  detection_order_nu: ArtinNu,
  local_isomorphism_at_base: Bool,
  lift_failure_mode: "nu_ge_2_realization_unliftable"
                   | "nu_eq_1_designated_direction_only_constant_lift_exists"
                   | "infinite_local_iso",
  universal_first_obstruction?: {
    nu: Nat, r_base: String, r_prime: String, kernel_dim: Nat,
    kappa_u_images: String[], kappa_u_nonzero: Bool,
    two_context_cech_matches: Bool, constant_lift_exists: Bool
  },
  composition_law?: {
    nu_u: ArtinNu, nu_v: ArtinNu, nu_vu: ArtinNu, min_law_verified: Bool
  },
  base_change?: {
    source_domain: String, target_domain: String,
    source_nu: ArtinNu, target_nu: ArtinNu, test_order: Nat,
    source_dr_generators: String[], abstract_tensor_nonzero: Bool,
    target_image_generators: String[], target_image_is_zero: Bool,
    flat_base_change: Bool, faithfully_flat: Bool
  }
}

DiagnosticsOutcomeDetail = {
  diagnostic_coeff: String, reading_adequate: Bool,
  d1_d0_zero_verified: Bool, cell_dims: [Nat, Nat, Nat],
  h0: String, h1: String, h2: String,
  h0_free_rank: Nat, h1_free_rank: Nat, h1_torsion: String[], h2_free_rank: Nat,
  block_decomposition: {
    law_name: String, value_label: String, cell_dims: [Nat, Nat, Nat],
    h0_free_rank: Nat, h1_free_rank: Nat, h1_torsion: String[]
  }[],
  coeff_change?: {
    source_domain: String, target_domain: String,
    is_flat: Bool, is_faithfully_flat: Bool,
    fixed_label_c0_dim: Nat, fixed_label_h0: String, fixed_label_h1: String,
    regenerated_c0_dim?: Nat, regenerated_h0?: String, regenerated_h1?: String,
    label_collision_map?: String,
    explicit_complex_check?: {
      source_h0: String, source_h1: String, target_h0: String, target_h1: String,
      flat_preservation_holds: Bool,
      designated_class_zero_in_source?: Bool,
      designated_class_zero_in_target?: Bool,
      torsion_vanished_in_target?: Bool
    }
  },
  strata: {
    partition: String[][], equations: String[], invertibles: String[],
    h0_free_rank: Nat, h1_free_rank: Nat, h2_free_rank: Nat
  }[],
  collisions: {
    label: String, ker_h1_r_dim: Nat, coker_h1_r_dim: Nat,
    coker_h0_rho_dim: Nat, im_h1_rho_dim: Nat,
    mayer_vietoris_identity_verified: Bool, h1_r_is_isomorphism: Bool,
    multi_stage_order_independent?: Bool
  }[],
  upper_semicontinuity_refutation?: {
    generic_partition: String[][], special_partition: String[][],
    generic_h1_dim: Nat, special_h1_dim: Nat,
    pseudo_coherent_complex_excluded: Bool, reason: String
  },
  r_point_contrast?: {
    ring: String,
    r_values_by_point: { [Label]: { [Source]: String } },
    r_values_differ: Bool,
    geometric_stalk_h1_dims: { [Label]: Nat },
    geometric_stalks_agree: Bool
  },
  dimension_realization?: {
    cycle_vertices: Nat, all_probes_matched: Bool,
    probe_results: {
      label: String, expected_indicator: Nat, computed_h1_dim: Nat, matched: Bool
    }[]
  }
}

ConstrainedRepairSummary = {
  allowed_items: String[], repair_exists: Bool,
  particular_delta?: { [Name]: String },
  torsor_basis: { [Name]: String }[],
  h0_operation_torsor_rank: Nat,
  reevaluation?: ReevalCheck
}

AtlasOutcomeDetail = {
  coeff_ring: String, num_vertices: Nat, num_edges: Nat,
  graph_connected: Bool, saga_sign_commutes_verified: Bool,
  real_residuals: { [EdgeName]: String },
  spanning_tree_edges: String[], chord_edges: String[],
  designated_class_o_b_coords: String[],
  designated_class_kappa_b_coords: String[],
  o_b_is_zero: Bool, kappa_b_is_zero: Bool,
  diagnostic_h1_rank: Nat,
  primitive_relation_connected_verified: Bool,
  z_to_q_zero_reflection_verified?: Bool,
  unconstrained_global_operation_exists: Bool,
  unconstrained_particular_lambda?: { [VertexName]: String },
  unconstrained_h0_torsor_rank: Nat,
  unconstrained_reevaluation?: ReevalCheck,
  vertex_constrained_repair: ConstrainedRepairSummary,
  edge_constrained_repair: ConstrainedRepairSummary,
  refinement?: {
    condition_c: {
      c0_support_image: Bool, c1_block_fiber_connected: Bool,
      c2_edge_lift: Bool, c3_fiber_rational_1_cycles: Bool,
      c4_face_lift: Bool, c5_edge_lift_unique: Bool,
      c6_self_loop: Bool, all_passed: Bool
    },
    cochain_map_commutes: Bool, h0_isomorphism: Bool, h1_isomorphism: Bool,
    designated_o_preserved: Bool, designated_kappa_preserved: Bool,
    repair_fiber_isomorphism_verified: Bool,
    inverse_reconstruction_verified: Bool,
    eval_condition_fiber_preserved?: Bool,
    forgetful_reading_contrast?: {
      adequacy_and_c0_c6_hold: Bool,
      eval_constant_on_fiber: Bool, eval_descends_to_coarse: Bool,
      condition_constant_on_fiber: Bool, condition_descends_to_coarse: Bool,
      sample_eval_values: { [Sample]: String },
      sample_condition_holds: { [Sample]: Bool }
    }
  },
  extended_language_non_transport?: {
    atomic_ops_commute: { [OpName]: Bool },
    all_atomic_ops_commute: Bool,
    extended_check_results: {
      name: String, kind: String, transport_preserved: Bool,
      before_values: String[], after_values: String[],
      law_residuals: String[], detail: String
    }[],
    all_extended_checks_preserved: Bool
  }
}

OccurrenceOutcomeDetail = {
  minimal_functional_classes: { [Sort]: String[][] },
  collisions: { kind: String, detail: String, derivation_steps: String[] }[],
  derivation_verified: Bool,
  context_closed_17_5: Bool,
  context_equivalence_classes: { [Sort]: String[][] },
  separating_contexts: {
    sort: String, lhs: String, rhs: String, context_expr: String, verified: Bool,
    lhs_value?: String, rhs_value?: String
  }[],
  coarsest_sound_exists: Bool,
  sound_identifications_count?: Nat,
  coarsest_sound_classes?: { [Sort]: String[][] },
  attribute_realization?: {
    eval_separation_kappa: { [Sort]: Nat },
    sound_identification_exists: Bool,
    minimal_sound_kappa_tuples: { [Sort]: Nat }[],
    selected_attribute_assignment: { [Sort]: { [Elem]: Nat } },
    failure_reason?: String,
    reevaluation?: ReevalCheck
  }
}

PartialOutcomeDetail = {
  completion_consistent: Bool,
  minimal_inconsistent_subsets: String[][],
  mus_verified: Bool,
  law_evaluations: {
    law_name: String,
    strong_kleene: "true" | "false" | "unknown",
    supervaluation: "true" | "false" | "indeterminate" | "vacuously_true",
    antecedent_regime?: String, conditional_conclusion_eval?: String,
    affine_normalized_eval?: String
  }[],
  kleene_soundness_verified: Bool,
  completion_count?: Nat,
  quantifier_hierarchy?: {
    E: Bool, U: Bool, G: Bool, Q: Bool,
    g_iff_u_and_q_verified: Bool,
    required_slot_sets: String[][],
    insufficiency_witness?: String
  },
  open_domain?: {
    is_full_substructure: Bool, all_fibers_locally_exhaustive: Bool,
    uncovered_fibers: String[],
    sub_law_eval: String, ambient_law_eval: String,
    positive_preserved: Bool, law_evaluations_match: Bool,
    affine_unique_repair_exists?: Bool,
    affine_image_dim?: Nat, affine_fiber_dim?: Nat,
    reevaluation?: ReevalCheck
  }
}

RevisionOutcomeDetail = {
  kind: String,
  before_consistent: Bool, after_consistent: Bool,
  monotonicity_applicable: Bool, monotonicity_preserved?: Bool,
  delta_coords: String[], invalidation_cone: String[], outside_cone_coords: String[],
  outside_projection_equal?: Bool,
  probe_results: {
    probe_name: String, outside_cone: Bool,
    before_eval: String, after_eval: String, invariant_satisfied: Bool
  }[],
  snf_reuse?: {
    coeff_domain: String, rank: Nat,
    diagonals: String[], cokernel_torsion: String[], cokernel_free_rank: Nat,
    umv_verified: Bool, reused_snf: Bool, after_solvable: Bool,
    after_particular?: String[], kernel_basis: String[][],
    inconsistency_cert_row?: Nat,
    reevaluation: ReevalCheck
  }
}

MultisourceOutcomeDetail = {
  pairwise_consistent: Bool, all_sources_consistent: Bool,
  minimal_conflict_sets: String[][], minimal_conflicts_verified: Bool,
  support_goal?: {
    all_candidates_consistent: Bool,
    minimal_supports: { support: String[], stability_verified: Bool, total_cost?: String }[],
    min_cost_supports: { support: String[], stability_verified: Bool, total_cost?: String }[],
    insufficiency_witness?: { [Coord]: String },
    post_verification_reeval_needed: Bool,
    post_verification_minimal_supports?: { support: String[], stability_verified: Bool, total_cost?: String }[],
    reevaluation?: ReevalCheck
  },
  triage_items?: {
    priority: "high_llm_candidate" | "medium_conflict" | "low_unverified",
    kind: "conflict_set" | "support_candidate" | "insufficient_candidates",
    source_ids: String[],
    candidate_ids: String[],
    origin_kinds: ("static_analysis" | "runtime_observation" | "llm_candidate" | "human_adopted")[],
    reason: String,
    locations: {
      source: String, path: String, span?: [Nat, Nat],
      line_start?: Nat, line_end?: Nat
    }[]
  }[]
}

ObservedAtomReport = {
  snapshot: String, atom: String, subject: String, field: String,
  coord: String, origin: String, status: "matched" | "digest_mismatch" | "missing_file" | "span_out_of_bounds",
  locations: {
    source: String, path: String, resolved_path: String,
    span?: [Nat, Nat], line_start?: Nat, line_end?: Nat,
    status: "matched" | "digest_mismatch" | "missing_file" | "span_out_of_bounds",
    actual_digest?: String
  }[]
}

EvidenceReport = {
  format: "archsig.evidence.report/1",
  root: String,
  all_fresh: Bool,
  counts: {
    sources: Nat, observed_atoms: Nat, matched: Nat,
    digest_mismatch: Nat, missing_file: Nat, span_out_of_bounds: Nat, stale: Nat
  },
  sources: {
    id: String, uri: String, expected_digest: String,
    actual_digest?: String, checked_paths: String[],
    status: "matched" | "digest_mismatch" | "missing_file" | "unreferenced"
  }[],
  observed_atoms: ObservedAtomReport[],
  stale_atoms: ObservedAtomReport[],
  verification: String
}

ImpactReport = {
  format: "archsig.impact/1",
  root: String,
  has_impact: Bool,
  freshness: { all_fresh: Bool, sources: Nat, observed_atoms: Nat, stale_atoms: Nat },
  counts: {
    universe_coords: Nat, delta: Nat, cone: Nat, outside_cone: Nat,
    affected_laws: Nat, unaffected_laws: Nat,
    affected_questions?: Nat, unaffected_questions?: Nat
  },
  delta: { coord: String, snapshot?: String, subject?: String, field?: String, status?: String, atom?: String }[],
  invalidation_cone: String[],
  outside_cone_coords: String[],
  affected: { atoms: Json[], laws: Json[], questions: Json[] },
  unaffected: { atoms: Json[], laws: Json[], questions: Json[] },
  provenance: { clauses: String[], outside_projection_equal?: Bool }
}

ProjectManifest = {
  format: "archsig.project/1", semantics: "archsig/0.6.0",
  atom_definitions: String[], law: String, archmap?: String,
  asks?: String[], max_file_bytes?: Nat, shigure_limits?: { [Key]: Nat }
}

DigestOutput = {
  format: "archsig.digest/1", semantics: "archsig/0.6.0",
  inputs: { id: String, bytes_digest: Digest, model_digest?: Digest }[],
  vocabularies: { namespace: String, version: String, digest: Digest,
                  dependencies: VocabularyBinding[], manifest: Json }[]
}

InspectOutput = {
  format: "archsig.inspect/1", semantics: "archsig/0.6.0",
  vocabularies: { namespace: String, version: String, digest: Digest }[],
  primitives: { name: QName, namespace: String, kind: String, fields: String[] }[],
  declarations?: { name: QName, kind: String, returns?: Type }[],
  shigure_declarations?: { total_count: Nat, [Category]: QName[] },
  sources?: Source[],
  origins?: { id: Id, mode: "observed"|"proposed"|"specification", method: String,
              kind?: "static_analysis"|"runtime_observation"|"llm_candidate"|"human_adopted" }[],
  snapshots?: Json[], missing_slots?: Json[]
}

InspectResultOutput = {
  format: "archsig.inspect-result/1", source_format: "archsig.result/4",
  status: RunStatus, exit_code: Nat, answers: Json[],
  issues?: Issue[], warnings?: Issue[], inputs?: InputIdentity[]
}

ApplicabilityCheck = { condition: String, clause: String, satisfied: Bool, detail?: String }
ShigureOriginRef = {
  origin_id: String,
  kind: "static_analysis" | "runtime_observation" | "llm_candidate" | "human_adopted",
  source_id?: String, path?: String, span?: [Nat, Nat],
  atom_ref?: String, law_declaration?: String
}
SilenceReason = {
  code: "unobserved_dependency" | "nonlinear_point_existence_out_of_scope"
      | "infinite_presentation_not_finitely_reducible" | "unsupported_coeff_ring"
      | "quotient_ideal_out_of_scope" | "open_condition_in_interaction"
      | "unbounded_search_out_of_scope" | "constructible_stratification_out_of_scope"
      | "finite_enumeration_out_of_scope" | "universal_ring_out_of_scope"
      | "non_noetherian_infinite_presentation" | "square_zero_condition_violated"
      | "syzygy_out_of_scope" | "artin_order_out_of_scope"
      | "diagnostics_stratification_out_of_scope" | "disconnected_graph_out_of_scope"
      | "unsupported_completion_class" | "operator_not_uniquely_determined"
      | "operator_revision_reuse_rejected" | "resource_limit_exceeded"
      | "applicability_condition_not_met",
  missing_slots?: String[],
  point_domain?: ShigurePointDomain,
  coeff_domain?: "Z" | "Q" | ["Fp", DecimalPrime],
  condition?: String,
  limit_name?: String,
  limit?: Nat,
  observed?: Nat,
  detail?: String,
  hint?: String
}
```

`verdict: "undetermined"` のときは、対応する `SavedAnswer.reasons` と `SummaryAnswer.reasons` に
`code: "unobserved"`（`unobserved_dependency` の場合）、`code: "resource_limit_exceeded"`（`resource_limit_exceeded` の場合：`--shigure-limit` 全 50 キーの上限超過を統一表現し、`limit_name` に超過キー名・`limit` に上限値・`observed` に実測値を設定し、トップレベル `status: "partial"` / 終了コード `2` で返す）、
または `code: "unsupported_algorithm"`（真の理論的・構造的な適用範囲外 `*_out_of_scope` 等の場合）の
Issue を付与し、`details` へ推奨対処案内 `hint` を補った `silence_reason` の構造体をそのまま保持する。
`provenance.origins` には、当該タスクが参照した Law 宣言と、実際に参照された `observed` 座標の ArchMap `Origin`（全 `SourceLocation`）だけを収集し、未参照の `Origin` は混入させない。
`lift.redundant_comparison.h0_matches` および `h1_matches` は、元の生成族と参照生成族（`ref_law`）の $H^0(D)$・$H^1(D)$ の抽象的な加群・ベクトル空間同型（体上は次元一致、$\mathbb{Z}$ 上は自由階数と不変因子の一致）を示す。
`path.valid_paths[].step_states` と `path.rejected_candidates[].intermediate_state` のキーには、`fixed_protocol_change_path` では `change_spec` のパラメータ名、`enlarged_protocol_execution_path` では対象位相の状態座標名を格納する。
`path.valid_paths[].intermediate_vertices` には、`fixed_protocol_change_path` では経路上の頂点名列、`enlarged_protocol_execution_path` では実行経路が通過した位相名列を格納し、`enlarged_protocol_execution_path` の `path.valid_paths[].composite_word_translation` には各操作名 `OpName` に加えて、`steps` 全体に対応する翻訳語列を予約キー `"sequence"` で格納する。
`restored.reevaluation.scope`・`diagram.restored_diagram.reevaluation.scope`・`path.valid_paths[].reevaluation.scope`・`transfer.restored_transfer.reevaluation.scope`・`lift.reevaluation.scope`・`lift.relative_cone.reevaluation.scope`・`lift.affine_repair.reevaluation.scope`・`atlas.unconstrained_reevaluation.scope`・`atlas.{vertex,edge}_constrained_repair.reevaluation.scope`・`occurrence.attribute_realization.reevaluation.scope`・`partial.open_domain.reevaluation.scope`・`revision.snf_reuse.reevaluation.scope`・`multisource.support_goal.reevaluation.scope`・`safe_scheme.reevaluation.scope`・`multi_lift.{triple_lift,nonabelian_overlap,future_req}.reevaluation.scope`・`open_repair.{closed_impossibility,internal_replace}.reevaluation.scope`・`hankel_realization.{synthesis,comparison}.reevaluation.scope` は常に `"mathematical_model_reevaluation"` とし、実ソースコードへの適用・再観測確認と区別する。なお `safe_scheme.groebner_basis` は係数域が `Q` / `Fp` のとき Gröbner 基底を、`Z` のときは安定化後の整数生成元列を格納する。
