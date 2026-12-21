-- 『Lean はなぜ証明できるのか』第23章　条文を型と命題に直す作法
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

structure Person where
  name : String
deriving Repr

structure Work where
  title : String
  author : Person
deriving Repr

def alice : Person := ⟨"Alice"⟩

def w1 : Work := ⟨"Poem", alice⟩

#eval w1

#eval w1.author.name

inductive Right where
  | moral      -- 著作者人格権
  | copyright  -- 著作権
deriving DecidableEq, Repr

#eval Right.moral == Right.copyright

example : Right.moral ≠ Right.copyright := by decide

def DefaultRule (cond : Prop) (override : Prop) (result : Prop) : Prop :=
  cond ∧ ¬ override → result

inductive Presumption where
  | reservedToTransferor   -- 譲渡した者に留保されたものと推定
  | transferred            -- 譲渡された
deriving Repr, DecidableEq

def presume (specified : Bool) : Presumption :=
  if specified then .transferred else .reservedToTransferor

#eval presume false

#eval presume true

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
structure Item where
  title : String
  published : Bool

def isPublished (x : Item) : Prop := sorry
-/
