import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range325Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range325Table : List Erdos1011PriceWitness := [
  ⟨325, 1, 8, 6, 34⟩,
  ⟨325, 4, 8, 6, 32⟩,
  ⟨325, 5, 8, 8, 50⟩,
  ⟨325, 64, 8, 8, 34⟩,
  ⟨325, 68, 8, 8, 50⟩,
  ⟨325, 256, 6, 8, 34⟩,
  ⟨325, 257, 6, 8, 48⟩,
  ⟨325, 260, 6, 8, 48⟩,
  ⟨325, 261, 6, 10, 52⟩,
  ⟨325, 320, 6, 10, 46⟩,
  ⟨325, 324, 6, 10, 50⟩,
  ⟨326, 2, 8, 6, 34⟩,
  ⟨326, 4, 8, 8, 34⟩,
  ⟨326, 64, 8, 6, 32⟩,
  ⟨326, 66, 8, 8, 50⟩,
  ⟨326, 68, 8, 8, 50⟩,
  ⟨326, 256, 6, 8, 34⟩,
  ⟨326, 258, 6, 8, 48⟩,
  ⟨326, 260, 6, 10, 46⟩,
  ⟨326, 320, 6, 8, 48⟩,
  ⟨326, 322, 6, 10, 52⟩,
  ⟨326, 324, 6, 10, 50⟩,
  ⟨327, 1, 6, 6, 36⟩,
  ⟨327, 2, 6, 6, 36⟩,
  ⟨327, 4, 6, 6, 36⟩,
  ⟨327, 5, 6, 8, 56⟩,
  ⟨327, 64, 6, 6, 36⟩,
  ⟨327, 66, 6, 8, 56⟩,
  ⟨327, 68, 6, 6, 56⟩,
  ⟨327, 256, 6, 6, 36⟩,
  ⟨327, 257, 6, 8, 56⟩,
  ⟨327, 258, 6, 8, 56⟩,
  ⟨327, 260, 6, 8, 56⟩,
  ⟨327, 261, 6, 8, 68⟩,
  ⟨327, 320, 6, 8, 56⟩,
  ⟨327, 322, 6, 8, 68⟩,
  ⟨327, 324, 6, 8, 66⟩,
  ⟨328, 8, 8, 8, 28⟩,
  ⟨328, 64, 8, 8, 28⟩,
  ⟨328, 72, 8, 8, 36⟩,
  ⟨328, 256, 8, 10, 26⟩,
  ⟨328, 264, 6, 10, 36⟩,
  ⟨328, 320, 6, 10, 36⟩,
  ⟨328, 328, 0, 10, 30⟩,
  ⟨329, 1, 8, 8, 32⟩,
  ⟨329, 8, 8, 6, 32⟩,
  ⟨329, 9, 8, 8, 48⟩,
  ⟨329, 64, 8, 8, 32⟩,
  ⟨329, 72, 8, 8, 48⟩,
  ⟨329, 256, 8, 8, 32⟩,
  ⟨329, 257, 6, 8, 50⟩,
  ⟨329, 264, 6, 8, 50⟩,
  ⟨329, 265, 6, 10, 52⟩,
  ⟨329, 320, 6, 8, 50⟩,
  ⟨329, 328, 6, 10, 52⟩,
  ⟨330, 2, 8, 6, 34⟩,
  ⟨330, 8, 8, 6, 36⟩,
  ⟨330, 10, 8, 6, 52⟩,
  ⟨330, 64, 8, 6, 36⟩,
  ⟨330, 66, 8, 6, 52⟩,
  ⟨330, 72, 8, 6, 52⟩,
  ⟨330, 74, 8, 8, 52⟩,
  ⟨330, 256, 6, 10, 32⟩,
  ⟨330, 258, 6, 8, 48⟩,
  ⟨330, 264, 6, 10, 46⟩,
  ⟨330, 266, 6, 10, 50⟩,
  ⟨330, 320, 6, 10, 46⟩,
  ⟨330, 322, 6, 10, 50⟩,
  ⟨330, 328, 4, 10, 46⟩,
  ⟨330, 330, 0, 10, 40⟩]

theorem erdos1011PriceS9A5L7Range325Keys : erdos1011PriceS9A5L7Range325Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range325Domain 325 6 := by decide +kernel

theorem erdos1011PriceS9A5L7Range325Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range325Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range325 {R J : Nat}
    (hR : 325 ≤ R ∧ R < 331) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range325Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range325Keys erdos1011PriceS9A5L7Range325Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range325
