-- 『Lean はなぜ証明できるのか』第26章　例題3 権利制限：「勝手に使ってよい」場合の条件
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

structure Copying where
  privateUse : Bool      -- 個人的・家庭内など、限られた範囲での使用が目的
  publicMachine : Bool   -- 公衆の使用に供する自動複製機器を用いる
  circumvention : Bool   -- 技術的保護手段の回避により可能になった複製を、その事実を知りながら行う

def PrivateCopyOk (c : Copying) : Prop :=
  c.privateUse = true ∧ c.publicMachine = false ∧ c.circumvention = false

instance (c : Copying) : Decidable (PrivateCopyOk c) := by
  unfold PrivateCopyOk; infer_instance

example : PrivateCopyOk ⟨true, false, false⟩ := by decide

example : ¬ PrivateCopyOk ⟨true, true, false⟩ := by decide

example : ¬ PrivateCopyOk ⟨false, false, false⟩ := by decide

theorem private_needs_purpose (c : Copying) (h : PrivateCopyOk c) :
    c.privateUse = true := h.1

structure Quote where
  published : Bool       -- 公表された著作物
  fairPractice : Bool    -- 公正な慣行に合致
  properScope : Bool     -- 目的上正当な範囲内

def QuoteOk (q : Quote) : Prop :=
  q.published = true ∧ q.fairPractice = true ∧ q.properScope = true

instance (q : Quote) : Decidable (QuoteOk q) := by
  unfold QuoteOk; infer_instance

example : QuoteOk ⟨true, true, true⟩ := by decide

example : ¬ QuoteOk ⟨false, true, true⟩ := by decide

example : ¬ QuoteOk ⟨true, true, false⟩ := by decide

def allQuotes : List Quote :=
  [true, false].flatMap fun a =>
    [true, false].flatMap fun b =>
      [true, false].map fun c => ⟨a, b, c⟩

#eval allQuotes.length

#eval (allQuotes.filter (fun q => decide (QuoteOk q))).length

example : (allQuotes.filter (fun q => decide (QuoteOk q))).length = 1 := by decide

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
theorem quote_published (q : Quote) (h : QuoteOk q) : q.published = true := by
  sorry
-/
