import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range145Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range145Table : List Erdos1011PriceWitness := [
  ⟨145, 1, 10, 10, 30⟩,
  ⟨145, 16, 10, 10, 30⟩,
  ⟨145, 17, 10, 10, 40⟩,
  ⟨145, 128, 10, 10, 30⟩,
  ⟨145, 129, 8, 10, 40⟩,
  ⟨145, 144, 8, 10, 40⟩,
  ⟨145, 145, 0, 10, 30⟩,
  ⟨146, 2, 10, 10, 30⟩,
  ⟨146, 16, 10, 10, 30⟩,
  ⟨146, 18, 10, 10, 40⟩,
  ⟨146, 128, 10, 10, 30⟩,
  ⟨146, 130, 8, 10, 40⟩,
  ⟨146, 144, 8, 10, 40⟩,
  ⟨146, 146, 0, 10, 30⟩,
  ⟨147, 1, 10, 10, 40⟩,
  ⟨147, 2, 10, 10, 40⟩,
  ⟨147, 16, 10, 8, 40⟩,
  ⟨147, 17, 10, 10, 60⟩,
  ⟨147, 18, 10, 10, 60⟩,
  ⟨147, 128, 10, 10, 40⟩,
  ⟨147, 129, 8, 10, 58⟩,
  ⟨147, 130, 8, 10, 58⟩,
  ⟨147, 144, 8, 10, 60⟩,
  ⟨147, 145, 8, 10, 58⟩,
  ⟨147, 146, 8, 10, 58⟩,
  ⟨148, 4, 10, 8, 30⟩,
  ⟨148, 16, 10, 8, 30⟩,
  ⟨148, 20, 10, 10, 40⟩,
  ⟨148, 128, 8, 10, 30⟩,
  ⟨148, 132, 8, 10, 38⟩,
  ⟨148, 144, 8, 10, 38⟩,
  ⟨148, 148, 0, 10, 30⟩,
  ⟨149, 1, 10, 8, 40⟩,
  ⟨149, 4, 10, 8, 38⟩,
  ⟨149, 5, 10, 8, 60⟩,
  ⟨149, 16, 10, 8, 40⟩,
  ⟨149, 17, 10, 8, 60⟩,
  ⟨149, 20, 10, 8, 60⟩,
  ⟨149, 21, 10, 10, 60⟩,
  ⟨149, 128, 8, 10, 38⟩,
  ⟨149, 129, 8, 10, 54⟩,
  ⟨149, 132, 8, 10, 56⟩,
  ⟨149, 133, 8, 10, 56⟩,
  ⟨149, 144, 8, 10, 54⟩,
  ⟨149, 145, 6, 10, 52⟩,
  ⟨149, 148, 8, 10, 56⟩,
  ⟨149, 149, 0, 10, 40⟩,
  ⟨150, 2, 10, 10, 40⟩,
  ⟨150, 4, 10, 8, 40⟩,
  ⟨150, 16, 10, 8, 38⟩,
  ⟨150, 18, 10, 10, 60⟩,
  ⟨150, 20, 10, 10, 60⟩,
  ⟨150, 128, 8, 10, 40⟩,
  ⟨150, 130, 8, 10, 54⟩,
  ⟨150, 132, 8, 10, 56⟩,
  ⟨150, 144, 8, 10, 58⟩,
  ⟨150, 146, 8, 10, 56⟩,
  ⟨150, 148, 8, 10, 58⟩,
  ⟨151, 1, 8, 8, 50⟩,
  ⟨151, 2, 8, 10, 48⟩,
  ⟨151, 4, 10, 8, 48⟩,
  ⟨151, 5, 8, 8, 76⟩,
  ⟨151, 16, 10, 6, 48⟩,
  ⟨151, 17, 8, 8, 74⟩,
  ⟨151, 18, 8, 10, 74⟩,
  ⟨151, 20, 8, 8, 76⟩,
  ⟨151, 21, 8, 10, 86⟩,
  ⟨151, 128, 8, 10, 48⟩,
  ⟨151, 129, 8, 10, 72⟩,
  ⟨151, 130, 8, 10, 70⟩,
  ⟨151, 132, 8, 10, 74⟩,
  ⟨151, 133, 8, 10, 82⟩,
  ⟨151, 144, 8, 10, 74⟩,
  ⟨151, 145, 8, 10, 82⟩,
  ⟨151, 146, 8, 10, 80⟩,
  ⟨151, 148, 8, 10, 84⟩,
  ⟨151, 149, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L7Range145Keys : erdos1011PriceS10A5L7Range145Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range145Domain 145 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range145Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range145Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range145 {R J : Nat}
    (hR : 145 ≤ R ∧ R < 152) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range145Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range145Keys erdos1011PriceS10A5L7Range145Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range145
