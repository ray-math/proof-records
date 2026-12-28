import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range120Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range120Table : List Erdos1011PriceWitness := [
  ⟨120, 8, 6, 6, 28⟩,
  ⟨120, 16, 6, 6, 28⟩,
  ⟨120, 32, 6, 6, 28⟩,
  ⟨120, 40, 6, 8, 42⟩,
  ⟨120, 64, 6, 6, 28⟩,
  ⟨120, 72, 6, 6, 42⟩,
  ⟨120, 80, 6, 8, 42⟩,
  ⟨121, 1, 6, 4, 30⟩,
  ⟨121, 8, 6, 6, 30⟩,
  ⟨121, 9, 6, 6, 48⟩,
  ⟨121, 16, 6, 6, 30⟩,
  ⟨121, 17, 6, 6, 50⟩,
  ⟨121, 32, 6, 6, 30⟩,
  ⟨121, 33, 6, 6, 50⟩,
  ⟨121, 40, 6, 6, 52⟩,
  ⟨121, 41, 4, 8, 60⟩,
  ⟨121, 64, 6, 6, 30⟩,
  ⟨121, 65, 6, 6, 48⟩,
  ⟨121, 72, 6, 6, 50⟩,
  ⟨121, 73, 6, 6, 56⟩,
  ⟨121, 80, 6, 6, 52⟩,
  ⟨121, 81, 4, 8, 60⟩,
  ⟨122, 2, 6, 4, 32⟩,
  ⟨122, 8, 6, 4, 34⟩,
  ⟨122, 10, 6, 6, 52⟩,
  ⟨122, 16, 6, 6, 34⟩,
  ⟨122, 18, 6, 6, 52⟩,
  ⟨122, 32, 6, 6, 34⟩,
  ⟨122, 34, 6, 6, 52⟩,
  ⟨122, 40, 6, 6, 54⟩,
  ⟨122, 42, 6, 8, 62⟩,
  ⟨122, 64, 6, 6, 34⟩,
  ⟨122, 66, 6, 6, 52⟩,
  ⟨122, 72, 6, 6, 52⟩,
  ⟨122, 74, 6, 6, 60⟩,
  ⟨122, 80, 4, 8, 54⟩,
  ⟨122, 82, 4, 8, 62⟩,
  ⟨123, 1, 4, 4, 36⟩,
  ⟨123, 2, 6, 4, 34⟩,
  ⟨123, 8, 6, 4, 34⟩,
  ⟨123, 9, 4, 4, 54⟩,
  ⟨123, 10, 4, 4, 56⟩,
  ⟨123, 16, 4, 6, 34⟩,
  ⟨123, 17, 4, 6, 52⟩,
  ⟨123, 18, 4, 6, 52⟩,
  ⟨123, 32, 4, 6, 34⟩,
  ⟨123, 33, 4, 6, 52⟩,
  ⟨123, 34, 4, 6, 52⟩,
  ⟨123, 40, 4, 6, 52⟩,
  ⟨123, 41, 4, 6, 64⟩,
  ⟨123, 42, 4, 6, 66⟩,
  ⟨123, 64, 4, 4, 36⟩,
  ⟨123, 65, 4, 6, 52⟩,
  ⟨123, 66, 4, 4, 54⟩,
  ⟨123, 72, 4, 4, 54⟩,
  ⟨123, 73, 4, 6, 62⟩,
  ⟨123, 74, 4, 6, 66⟩,
  ⟨123, 80, 4, 6, 52⟩,
  ⟨123, 81, 3, 6, 64⟩,
  ⟨123, 82, 4, 6, 64⟩,
  ⟨124, 4, 6, 4, 30⟩,
  ⟨124, 8, 6, 6, 30⟩,
  ⟨124, 16, 6, 6, 30⟩,
  ⟨124, 20, 6, 6, 50⟩,
  ⟨124, 32, 6, 6, 30⟩,
  ⟨124, 36, 6, 6, 50⟩,
  ⟨124, 40, 4, 8, 50⟩,
  ⟨124, 64, 6, 4, 30⟩,
  ⟨124, 68, 6, 6, 48⟩,
  ⟨124, 72, 6, 6, 50⟩,
  ⟨124, 80, 6, 6, 50⟩,
  ⟨124, 84, 4, 8, 60⟩]

theorem erdos1011PriceS9A4L9Range120Keys : erdos1011PriceS9A4L9Range120Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range120Domain 120 5 := by decide +kernel

theorem erdos1011PriceS9A4L9Range120Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range120Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range120 {R J : Nat}
    (hR : 120 ≤ R ∧ R < 125) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range120Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range120Keys erdos1011PriceS9A4L9Range120Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range120
