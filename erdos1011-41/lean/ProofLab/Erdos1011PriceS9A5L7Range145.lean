import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range145Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range145Table : List Erdos1011PriceWitness := [
  ⟨145, 1, 8, 8, 28⟩,
  ⟨145, 16, 8, 8, 28⟩,
  ⟨145, 17, 8, 8, 36⟩,
  ⟨145, 128, 8, 10, 26⟩,
  ⟨145, 129, 6, 10, 36⟩,
  ⟨145, 144, 6, 10, 36⟩,
  ⟨145, 145, 0, 10, 30⟩,
  ⟨146, 2, 8, 8, 28⟩,
  ⟨146, 16, 8, 8, 28⟩,
  ⟨146, 18, 8, 8, 36⟩,
  ⟨146, 128, 8, 10, 26⟩,
  ⟨146, 130, 6, 10, 36⟩,
  ⟨146, 144, 6, 10, 36⟩,
  ⟨146, 146, 0, 10, 30⟩,
  ⟨147, 1, 8, 8, 32⟩,
  ⟨147, 2, 8, 8, 32⟩,
  ⟨147, 16, 8, 6, 32⟩,
  ⟨147, 17, 8, 8, 48⟩,
  ⟨147, 18, 8, 8, 48⟩,
  ⟨147, 128, 8, 8, 32⟩,
  ⟨147, 129, 6, 8, 50⟩,
  ⟨147, 130, 6, 8, 50⟩,
  ⟨147, 144, 6, 8, 50⟩,
  ⟨147, 145, 6, 10, 52⟩,
  ⟨147, 146, 6, 10, 52⟩,
  ⟨148, 4, 10, 6, 28⟩,
  ⟨148, 16, 10, 6, 28⟩,
  ⟨148, 20, 10, 8, 36⟩,
  ⟨148, 128, 6, 10, 26⟩,
  ⟨148, 132, 6, 10, 34⟩,
  ⟨148, 144, 6, 10, 34⟩,
  ⟨148, 148, 0, 10, 30⟩,
  ⟨149, 1, 8, 6, 36⟩,
  ⟨149, 4, 8, 6, 34⟩,
  ⟨149, 5, 8, 6, 52⟩,
  ⟨149, 16, 8, 6, 36⟩,
  ⟨149, 17, 8, 6, 52⟩,
  ⟨149, 20, 8, 6, 52⟩,
  ⟨149, 21, 8, 8, 52⟩,
  ⟨149, 128, 6, 10, 32⟩,
  ⟨149, 129, 6, 10, 46⟩,
  ⟨149, 132, 6, 8, 48⟩,
  ⟨149, 133, 6, 10, 50⟩,
  ⟨149, 144, 6, 10, 46⟩,
  ⟨149, 145, 4, 10, 46⟩,
  ⟨149, 148, 6, 10, 50⟩,
  ⟨149, 149, 0, 10, 40⟩,
  ⟨150, 2, 8, 8, 34⟩,
  ⟨150, 4, 8, 6, 34⟩,
  ⟨150, 16, 8, 6, 32⟩,
  ⟨150, 18, 8, 8, 50⟩,
  ⟨150, 20, 8, 8, 50⟩,
  ⟨150, 128, 6, 8, 34⟩,
  ⟨150, 130, 6, 10, 46⟩,
  ⟨150, 132, 6, 8, 48⟩,
  ⟨150, 144, 6, 8, 48⟩,
  ⟨150, 146, 6, 10, 50⟩,
  ⟨150, 148, 6, 10, 52⟩,
  ⟨151, 1, 6, 6, 40⟩,
  ⟨151, 2, 6, 8, 38⟩,
  ⟨151, 4, 8, 6, 38⟩,
  ⟨151, 5, 6, 6, 60⟩,
  ⟨151, 16, 8, 4, 38⟩,
  ⟨151, 17, 6, 6, 58⟩,
  ⟨151, 18, 6, 8, 58⟩,
  ⟨151, 20, 6, 6, 60⟩,
  ⟨151, 21, 6, 8, 68⟩,
  ⟨151, 128, 6, 8, 38⟩,
  ⟨151, 129, 6, 8, 58⟩,
  ⟨151, 130, 6, 8, 58⟩,
  ⟨151, 132, 6, 8, 58⟩,
  ⟨151, 133, 6, 8, 68⟩,
  ⟨151, 144, 6, 8, 58⟩,
  ⟨151, 145, 6, 8, 66⟩,
  ⟨151, 146, 4, 8, 68⟩,
  ⟨151, 148, 6, 8, 68⟩,
  ⟨151, 149, 6, 8, 68⟩]

theorem erdos1011PriceS9A5L7Range145Keys : erdos1011PriceS9A5L7Range145Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range145Domain 145 7 := by decide +kernel

theorem erdos1011PriceS9A5L7Range145Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range145Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range145 {R J : Nat}
    (hR : 145 ≤ R ∧ R < 152) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range145Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range145Keys erdos1011PriceS9A5L7Range145Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range145
