-- 『Lean はなぜ証明できるのか』第6章　自然数と足し算：積み木と手順書
-- 本に載せているコードを、順にまとめたものです。教育情報分析研究会　MIT License
-- 動作確認：Lean 4.35.0・Mathlib（v4.35.0）

#print Nat

inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat

namespace MyNat

def add : MyNat → MyNat → MyNat
  | n, zero => n
  | n, succ m => succ (add n m)

end MyNat

namespace MyNat

def one : MyNat := succ zero
def two : MyNat := succ one
def four : MyNat := succ (succ two)

example : add two two = four := rfl

#reduce add two two

end MyNat

/- 本文で、わざと通らない例として示したコードです（実行するとエラーになります）。試すときは、コメントを外してください。
example (n : MyNat) : MyNat.add n .zero = n := rfl   -- 通る
example (n : MyNat) : MyNat.add .zero n = n := rfl   -- 通らない
-/

namespace MyNat

theorem zero_add' (n : MyNat) : add zero n = n := by
  induction n with
  | zero =>
    rfl
  | succ k ih =>
    show succ (add zero k) = succ k
    rw [ih]

end MyNat

/- 演習です（sorry を埋めて完成させます）。試すときは、コメントを外してください。
namespace MyNat

def mul : MyNat → MyNat → MyNat
  | _, zero => sorry         -- n × 0 は？
  | n, succ m => sorry       -- n × (m の次) = (n × m) + n

example : mul two two = four := rfl

end MyNat
-/
