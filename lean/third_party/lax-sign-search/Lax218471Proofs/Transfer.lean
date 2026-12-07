import Lax218471Proofs.RoutineComposition

namespace Lax218471Proofs.Transfer

open Turing RoutineComposition

variable {J S F A L : Type} {Δ : J → Type} [DecidableEq J] [Inhabited A]

def jump (next : Option L) : TM2.Stmt Δ L S :=
  match next with | none => .halt | some l => .goto (fun _ => l)

def stmt (reg : S ≃ F × Option A) (src dst : J)
    (read : Δ src → A) (write : A → Δ dst) (self : L) (next : Option L) :
    TM2.Stmt Δ L S :=
  .peek src (fun v a => reg.symm ((reg v).1, a.map read))
    (.branch (fun v => (reg v).2.isSome)
      (.pop src (fun v _ => v)
        (.push dst (fun v => write ((reg v).2.getD default)) (.goto (fun _ => self))))
      (jump next))

def data (base : ∀ j, List (Δ j)) (src dst : J)
    (xs : List (Δ src)) (ys : List (Δ dst)) : ∀ j, List (Δ j) :=
  Function.update (Function.update base src xs) dst ys

theorem data_src (base : ∀ j, List (Δ j)) (src dst : J) (hne : src ≠ dst)
    (xs : List (Δ src)) (ys : List (Δ dst)) : data base src dst xs ys src = xs := by
  simp [data, hne]

theorem data_dst (base : ∀ j, List (Δ j)) (src dst : J)
    (xs : List (Δ src)) (ys : List (Δ dst)) : data base src dst xs ys dst = ys := by
  simp [data]

theorem update_src (base : ∀ j, List (Δ j)) (src dst : J) (hne : src ≠ dst)
    (xs zs : List (Δ src)) (ys : List (Δ dst)) :
    Function.update (data base src dst xs ys) src zs = data base src dst zs ys := by
  funext j
  by_cases hs : j = src
  · subst j; simp [data, hne]
  · by_cases hd : j = dst
    · subst j; simp [data, hne, Ne.symm hne]
    · simp [data, hs, hd]

theorem update_dst (base : ∀ j, List (Δ j)) (src dst : J)
    (xs : List (Δ src)) (ys zs : List (Δ dst)) :
    Function.update (data base src dst xs ys) dst zs = data base src dst xs zs := by
  simp [data]

def cfg (reg : S ≃ F × Option A) (src dst : J) (base : ∀ j, List (Δ j))
    (l : Option L) (frame : F) (scratch : Option A)
    (xs : List (Δ src)) (ys : List (Δ dst)) : TM2.Cfg Δ L S :=
  ⟨l, reg.symm (frame, scratch), data base src dst xs ys⟩

theorem step_nil (reg : S ≃ F × Option A) (src dst : J) (hne : src ≠ dst)
    (read : Δ src → A) (write : A → Δ dst) (self : L) (next : Option L)
    (base : ∀ j, List (Δ j)) (frame : F) (scratch : Option A) (ys : List (Δ dst)) :
    TM2.stepAux (stmt reg src dst read write self next)
      (reg.symm (frame, scratch)) (data base src dst [] ys) =
      cfg reg src dst base next frame none [] ys := by
  cases next <;> simp [stmt, TM2.stepAux, data_src, hne, jump, cfg]

theorem step_cons (reg : S ≃ F × Option A) (src dst : J) (hne : src ≠ dst)
    (read : Δ src → A) (write : A → Δ dst) (self : L) (next : Option L)
    (base : ∀ j, List (Δ j)) (frame : F) (scratch : Option A)
    (x : Δ src) (xs : List (Δ src)) (ys : List (Δ dst)) :
    TM2.stepAux (stmt reg src dst read write self next)
      (reg.symm (frame, scratch)) (data base src dst (x :: xs) ys) =
      cfg reg src dst base (some self) frame (some (read x)) xs (write (read x) :: ys) := by
  simp [stmt, TM2.stepAux, data_src, data_dst, update_src, update_dst, hne, cfg]

theorem runs (reg : S ≃ F × Option A) (src dst : J) (hne : src ≠ dst)
    (read : Δ src → A) (write : A → Δ dst) (self : L) (next : Option L)
    (code : L → TM2.Stmt Δ L S) (hcode : code self = stmt reg src dst read write self next)
    (base : ∀ j, List (Δ j)) (frame : F) (scratch : Option A)
    (xs : List (Δ src)) (ys : List (Δ dst)) :
    Runs (TM2.step code) (cfg reg src dst base (some self) frame scratch xs ys)
      (cfg reg src dst base next frame none [] ((xs.map (write ∘ read)).reverse ++ ys))
      (xs.length + 1) := by
  induction xs generalizing scratch ys with
  | nil =>
      apply Runs.one
      simp only [cfg, TM2.step, hcode]
      congr 1
      exact step_nil reg src dst hne read write self next base frame scratch ys
  | cons x xs ih =>
      have hs : TM2.step code (cfg reg src dst base (some self) frame scratch (x :: xs) ys) =
          some (cfg reg src dst base (some self) frame (some (read x)) xs (write (read x) :: ys)) := by
        simp only [cfg, TM2.step, hcode]
        congr 1
        exact step_cons reg src dst hne read write self next base frame scratch x xs ys
      have hh := Runs.cons hs (ih (some (read x)) (write (read x) :: ys))
      simpa [List.reverse_cons, List.append_assoc] using hh

end Lax218471Proofs.Transfer
