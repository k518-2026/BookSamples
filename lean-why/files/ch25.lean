-- 『Lean はなぜ証明できるのか』第25章　例題2 権利の帰属：誰が著作者で、誰が権利を持つか
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

structure Situation where
  initiative : Bool       -- 法人等の発意に基づく
  onDuty : Bool           -- 業務に従事する者が職務上作成
  publishedAsOwn : Bool   -- 法人等が自己の著作の名義の下に公表
  otherRule : Bool        -- 法人等以外を著作者とする別段の定め（契約・勤務規則その他）がある
  isProgram : Bool        -- プログラムの著作物か

inductive Author where
  | corporation
  | creator
deriving Repr, DecidableEq

def CorporateAuthor (s : Situation) : Prop :=
  s.initiative = true ∧ s.onDuty = true ∧ s.otherRule = false ∧
    (s.isProgram = true ∨ s.publishedAsOwn = true)

instance (s : Situation) : Decidable (CorporateAuthor s) := by
  unfold CorporateAuthor; infer_instance

def authorOf (s : Situation) : Author :=
  if CorporateAuthor s then .corporation else .creator

def s1 : Situation := ⟨true, true, true, false, false⟩   -- 条件がすべてそろう
def s2 : Situation := ⟨true, true, true, true, false⟩    -- 別段の定めがある
def s3 : Situation := ⟨true, true, false, false, false⟩  -- 自己の名義で公表していない
def s4 : Situation := ⟨true, true, false, false, true⟩   -- プログラム（公表の条件は不要）

example : authorOf s1 = .corporation := by decide

example : authorOf s2 = .creator := by decide

example : authorOf s3 = .creator := by decide

example : authorOf s4 = .corporation := by decide

theorem otherRule_blocks (s : Situation) (h : s.otherRule = true) :
    authorOf s = .creator := by
  unfold authorOf CorporateAuthor
  simp [h]

theorem no_initiative_blocks (s : Situation) (h : s.initiative = false) :
    authorOf s = .creator := by
  unfold authorOf CorporateAuthor
  simp [h]

inductive Right where
  | moral      -- 著作者人格権
  | copyright  -- 著作権
deriving DecidableEq, Repr

def Transferable : Right → Prop
  | .moral => False
  | .copyright => True

instance : DecidablePred Transferable := fun r => by
  cases r <;> (unfold Transferable; infer_instance)

example : ¬ Transferable .moral := by decide

example : Transferable .copyright := by decide

structure Person where
  name : String

structure Holding where
  moralHolder : Person
  copyrightHolder : Person

def transferCopyright (h : Holding) (to : Person) : Holding :=
  { h with copyrightHolder := to }

theorem moral_unchanged (h : Holding) (p : Person) :
    (transferCopyright h p).moralHolder = h.moralHolder := rfl

theorem copyright_moves (h : Holding) (p : Person) :
    (transferCopyright h p).copyrightHolder = p := rfl

def reserved27_28 (listed : Bool) : Prop := listed = false

instance (l : Bool) : Decidable (reserved27_28 l) :=
  inferInstanceAs (Decidable (l = false))

example : reserved27_28 false := rfl

example : ¬ reserved27_28 true := by decide

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
theorem program_corporate (s : Situation)
    (h1 : s.initiative = true) (h2 : s.onDuty = true)
    (h3 : s.otherRule = false) (h4 : s.isProgram = true) :
    authorOf s = .corporation := by
  unfold authorOf CorporateAuthor
  sorry
-/
