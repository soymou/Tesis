import Seely.Syntax
import Seely.Typing
import Seely.Equality

namespace Seely

/--
  Lema 1.3 (Seely 1.3): Si a,b,c ∈ A, d ∈ eq(a, b), e ∈ eq(b, c), entonces hay
  térmninos S(a, b, d) ∈ eq(b, a) y T(a, b, c, d, e) ∈ eq(a, c).
  Si f : A → B, entonces hay un término Ap(a, b, d, f) ∈ eq(f a, f b).
-/

namespace Lemma1_3

  /--
    (i) Simetría S(a, b, d)
    Dado d : eq(a, b) construimos S(a, b, d) : eq(b, a)
    Estrategia: Usamos la eliminació del tipo igualdad (J)
    - Motivo : y ↦ (y = a)
    - Caso base : a = a (por refl a)
    - Inducción sobre d
  -/

  def Sym (a b d : Tm) : Tm :=
    let y := "y" -- Variable ligada en el motivo
    let B := Ty.eq (Tm.var y) a -- Motivo: y ↦ (y = a
    let base := Tm.refl a -- Caso base: refl a : eq(a, a)
    Tm.J y B base a b d






end Lemma1_3

end Seely
