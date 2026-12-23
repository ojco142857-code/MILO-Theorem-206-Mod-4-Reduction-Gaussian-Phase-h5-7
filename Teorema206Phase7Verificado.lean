import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Teorema206Phase7

namespace MILO.Teorema206

open MILO.CierreFamilia_5a_17_661.Bloque1

/-!
# Teorema #206 de MILO (`phase7`) — Verificación ampliada

Contiene cinco motores estructurales y el Teorema Maestro alrededor de `phase7`
(`FORMAL_N3/Codigo01_MILO661_Bloque1_Mod7_Normas_Barrera.lean`, líneas 95–96, Código `#1`):

1. `normalizacion_y_ciclo_cuatro_h5_7`: origen gaussiano `25 * h5_7 = (1 + 2i)^4 (mod 7)`,
   norma unitaria `0^2 + 1^2 = 1`, y evaluación explícita de `gp h5_7 a` según `a % 4 ∈ {0, 1, 2, 3}`.
2. `paridad_y_parte_imaginaria_h5_7`: reducción con signo módulo `2` y ley exacta de la
   parte imaginaria `(gp h5_7 a).2` según la paridad de `a : ℕ` (`0` si `a` par; `±1` si `a` impar).
3. `generalizacion_unidad_imaginaria_anillo`: extensión universal de `phase7` a cualquier
   anillo conmutativo `R` (`gp ((0, 1) : G R) a = gp (0, 1) (a % 4)`).
4. `puente_exclusion_c1_mod7_codigo01`: puente directo a la exclusión modular en `c = 1`
   para todos los exponentes `a : ℕ` de la familia `L = 5^a * 17 * 661` (`¬ signedRelation`).
5. `necesidad_periodo_4_y_contraste_206`: minimalidad exacta del período `4`, distinción de
   las 4 clases en `G (ZMod 7)` y contraste con `h5_191 = (15, 106)` en `G (ZMod 191)`.
-/

/-! ### Motor 1: Origen gaussiano y evaluación exacta en las 4 clases módulo `4` -/

theorem normalizacion_y_ciclo_cuatro_h5_7 :
    gm h5_7 (25, 0) = gp (1, 2) 4 ∧
    h5_7.1 ^ 2 + h5_7.2 ^ 2 = (1 : ZMod 7) ∧
    (∀ a : ℕ,
      (a % 4 = 0 → gp h5_7 a = (1, 0)) ∧
      (a % 4 = 1 → gp h5_7 a = (0, 1)) ∧
      (a % 4 = 2 → gp h5_7 a = (-1, 0)) ∧
      (a % 4 = 3 → gp h5_7 a = (0, -1))) := by
  refine ⟨by decide, by decide, ?_⟩
  intro a
  rw [phase7 a]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; rw [h]; decide
  · intro h; rw [h]; decide
  · intro h; rw [h]; decide
  · intro h; rw [h]; decide

/-! ### Motor 2: Reducción con signo módulo `2` y ley de la parte imaginaria -/

theorem paridad_y_parte_imaginaria_h5_7 (a : ℕ) :
    (gp h5_7 a = gp h5_7 (a % 2) ∨ gp h5_7 a = gn (gp h5_7 (a % 2))) ∧
    (a % 2 = 0 → (gp h5_7 a).2 = (0 : ZMod 7)) ∧
    (a % 2 = 1 → (gp h5_7 a).2 = (1 : ZMod 7) ∨ (gp h5_7 a).2 = (-1 : ZMod 7)) := by
  have hcyc := normalizacion_y_ciclo_cuatro_h5_7.2.2 a
  refine ⟨?_, ?_, ?_⟩
  · rw [phase7 a]
    have hcases : a % 4 = a % 2 ∨ a % 4 = a % 2 + 2 := by omega
    rcases hcases with h | h
    · exact Or.inl (congrArg (gp h5_7) h)
    · right
      rw [h, gp_add, period7.1]
      apply Prod.ext <;> simp [gm, gn]
  · intro heven
    have h02 : a % 4 = 0 ∨ a % 4 = 2 := by omega
    rcases h02 with h0 | h2
    · rw [hcyc.1 h0]
    · rw [hcyc.2.2.1 h2]
  · intro hodd
    have h13 : a % 4 = 1 ∨ a % 4 = 3 := by omega
    rcases h13 with h1 | h3
    · left; rw [hcyc.2.1 h1]
    · right; rw [hcyc.2.2.2 h3]

/-! ### Motor 3: Generalización universal a cualquier anillo conmutativo `R` -/

theorem generalizacion_unidad_imaginaria_anillo {R : Type*} [CommRing R] (a : ℕ) :
    gp ((0, 1) : G R) a = gp ((0, 1) : G R) (a % 4) := by
  have h4 : gp ((0, 1) : G R) 4 = (1, 0) := by
    apply Prod.ext <;> simp [gp, gm]
  exact gp_mod_period ((0, 1) : G R) 4 a h4

/-! ### Motor 4: Puente directo a la exclusión modular de `c = 1` en Código `#1` -/

abbrev signedRelation7 (d0 d17 dr : ZMod 7) : Prop :=
  2 * dr = d0 + d17 ∨ 2 * dr = d0 - d17 ∨
  2 * dr = -d0 + d17 ∨ 2 * dr = -d0 - d17

theorem puente_exclusion_c1_mod7_codigo01 (a : ℕ) (d17 dr : ZMod 7) :
    (a % 2 = 0 → (d17 = 1 ∨ d17 = -1) → (dr = 1 ∨ dr = -1) →
      ¬ signedRelation7 (gp h5_7 a).2 d17 dr) ∧
    (a % 2 = 1 → d17 = 0 → dr = 0 →
      ¬ signedRelation7 (gp h5_7 a).2 d17 dr) := by
  have him := paridad_y_parte_imaginaria_h5_7 a
  constructor
  · intro heven h17 hr
    rw [him.2.1 heven]
    rcases h17 with rfl | rfl <;> rcases hr with rfl | rfl <;> decide
  · intro hodd h17 hr
    subst h17; subst hr
    rcases him.2.2 hodd with h1 | hm1
    · rw [h1]; decide
    · rw [hm1]; decide

/-! ### Motor 5: Minimalidad del período `4` y contraste con módulo `191` -/

theorem necesidad_periodo_4_y_contraste_206 :
    (gp h5_7 2 ≠ gp h5_7 0) ∧
    (∀ i j : Fin 4, i ≠ j → gp h5_7 i.val ≠ gp h5_7 j.val) ∧
    (gp ((15, 106) : G (ZMod 191)) 4 ≠ (1, 0)) := by
  refine ⟨by decide, by decide, by decide⟩

/-! ### Teorema Maestro del paquete #206 -/

theorem teorema_206_maestro :
    (∀ a : ℕ, gp h5_7 a = gp h5_7 (a % 4)) ∧
    (∀ a : ℕ, (a % 2 = 0 → (gp h5_7 a).2 = (0 : ZMod 7)) ∧
      (a % 2 = 1 → (gp h5_7 a).2 = (1 : ZMod 7) ∨ (gp h5_7 a).2 = (-1 : ZMod 7))) ∧
    (∀ a : ℕ, ∀ d17 dr : ZMod 7,
      a % 2 = 0 → (d17 = 1 ∨ d17 = -1) → (dr = 1 ∨ dr = -1) →
      ¬ signedRelation7 (gp h5_7 a).2 d17 dr) ∧
    (∀ a : ℕ, ∀ d17 dr : ZMod 7,
      a % 2 = 1 → d17 = 0 → dr = 0 →
      ¬ signedRelation7 (gp h5_7 a).2 d17 dr) :=
  ⟨phase7,
   fun a => (paridad_y_parte_imaginaria_h5_7 a).2,
   fun a d17 dr => (puente_exclusion_c1_mod7_codigo01 a d17 dr).1,
   fun a d17 dr => (puente_exclusion_c1_mod7_codigo01 a d17 dr).2⟩

#print axioms phase7
#print axioms normalizacion_y_ciclo_cuatro_h5_7
#print axioms paridad_y_parte_imaginaria_h5_7
#print axioms generalizacion_unidad_imaginaria_anillo
#print axioms puente_exclusion_c1_mod7_codigo01
#print axioms necesidad_periodo_4_y_contraste_206
#print axioms teorema_206_maestro

end MILO.Teorema206
