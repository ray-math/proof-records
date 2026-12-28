import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range241Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range241Table : List Erdos1011PriceWitness := [
  ⟨241, 1, 6, 4, 32⟩,
  ⟨241, 16, 6, 6, 34⟩,
  ⟨241, 17, 6, 6, 52⟩,
  ⟨241, 32, 6, 6, 34⟩,
  ⟨241, 33, 6, 6, 52⟩,
  ⟨241, 64, 6, 6, 34⟩,
  ⟨241, 65, 6, 6, 52⟩,
  ⟨241, 80, 4, 8, 54⟩,
  ⟨241, 81, 4, 8, 62⟩,
  ⟨241, 128, 6, 4, 34⟩,
  ⟨241, 129, 6, 6, 52⟩,
  ⟨241, 144, 6, 6, 52⟩,
  ⟨241, 145, 6, 6, 60⟩,
  ⟨241, 160, 6, 6, 54⟩,
  ⟨241, 161, 6, 8, 62⟩,
  ⟨242, 2, 6, 4, 30⟩,
  ⟨242, 16, 6, 6, 30⟩,
  ⟨242, 18, 6, 6, 48⟩,
  ⟨242, 32, 6, 6, 30⟩,
  ⟨242, 34, 6, 6, 50⟩,
  ⟨242, 64, 6, 6, 30⟩,
  ⟨242, 66, 6, 6, 50⟩,
  ⟨242, 80, 6, 6, 52⟩,
  ⟨242, 82, 4, 8, 60⟩,
  ⟨242, 128, 6, 6, 30⟩,
  ⟨242, 130, 6, 6, 48⟩,
  ⟨242, 144, 6, 6, 50⟩,
  ⟨242, 146, 6, 6, 56⟩,
  ⟨242, 160, 6, 6, 52⟩,
  ⟨242, 162, 4, 8, 60⟩,
  ⟨243, 1, 6, 4, 34⟩,
  ⟨243, 2, 4, 4, 36⟩,
  ⟨243, 16, 4, 4, 36⟩,
  ⟨243, 17, 4, 4, 54⟩,
  ⟨243, 18, 4, 6, 52⟩,
  ⟨243, 32, 4, 6, 34⟩,
  ⟨243, 33, 4, 6, 52⟩,
  ⟨243, 34, 4, 6, 52⟩,
  ⟨243, 64, 4, 6, 34⟩,
  ⟨243, 65, 4, 6, 52⟩,
  ⟨243, 66, 4, 6, 52⟩,
  ⟨243, 80, 4, 6, 52⟩,
  ⟨243, 81, 4, 6, 64⟩,
  ⟨243, 82, 3, 6, 64⟩,
  ⟨243, 128, 6, 4, 34⟩,
  ⟨243, 129, 4, 4, 56⟩,
  ⟨243, 130, 4, 4, 54⟩,
  ⟨243, 144, 4, 4, 54⟩,
  ⟨243, 145, 4, 6, 66⟩,
  ⟨243, 146, 4, 6, 62⟩,
  ⟨243, 160, 4, 6, 52⟩,
  ⟨243, 161, 4, 6, 66⟩,
  ⟨243, 162, 4, 6, 64⟩,
  ⟨244, 4, 6, 4, 32⟩,
  ⟨244, 16, 6, 4, 34⟩,
  ⟨244, 20, 6, 6, 52⟩,
  ⟨244, 32, 6, 6, 34⟩,
  ⟨244, 36, 6, 6, 52⟩,
  ⟨244, 64, 6, 6, 34⟩,
  ⟨244, 68, 6, 6, 52⟩,
  ⟨244, 80, 6, 6, 54⟩,
  ⟨244, 84, 6, 8, 62⟩,
  ⟨244, 128, 6, 6, 34⟩,
  ⟨244, 132, 6, 6, 52⟩,
  ⟨244, 144, 6, 6, 52⟩,
  ⟨244, 148, 6, 6, 60⟩,
  ⟨244, 160, 4, 8, 54⟩,
  ⟨244, 164, 4, 8, 62⟩]

theorem erdos1011PriceS9A4L9Range241Keys : erdos1011PriceS9A4L9Range241Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range241Domain 241 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range241Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range241Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range241 {R J : Nat}
    (hR : 241 ≤ R ∧ R < 245) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range241Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range241Keys erdos1011PriceS9A4L9Range241Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range241
