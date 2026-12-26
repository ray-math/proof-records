import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange136Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange136Table : List Erdos1011PriceWitness := [
  ⟨136, 8, 10, 12, 66⟩,
  ⟨136, 128, 10, 14, 28⟩,
  ⟨136, 136, 0, 14, 28⟩,
  ⟨137, 1, 10, 10, 64⟩,
  ⟨137, 8, 10, 10, 64⟩,
  ⟨137, 9, 10, 12, 74⟩,
  ⟨137, 128, 10, 14, 38⟩,
  ⟨137, 129, 10, 14, 50⟩,
  ⟨137, 136, 10, 14, 50⟩,
  ⟨137, 137, 0, 14, 42⟩,
  ⟨138, 2, 10, 10, 64⟩,
  ⟨138, 8, 10, 10, 64⟩,
  ⟨138, 10, 10, 12, 74⟩,
  ⟨138, 128, 10, 14, 38⟩,
  ⟨138, 130, 10, 14, 50⟩,
  ⟨138, 136, 10, 14, 50⟩,
  ⟨138, 138, 0, 14, 42⟩,
  ⟨139, 1, 10, 10, 60⟩,
  ⟨139, 2, 10, 10, 60⟩,
  ⟨139, 8, 10, 8, 60⟩,
  ⟨139, 9, 10, 10, 82⟩,
  ⟨139, 10, 10, 10, 82⟩,
  ⟨139, 128, 10, 12, 48⟩,
  ⟨139, 129, 10, 12, 70⟩,
  ⟨139, 130, 10, 12, 70⟩,
  ⟨139, 136, 10, 12, 70⟩,
  ⟨139, 137, 10, 12, 74⟩,
  ⟨139, 138, 10, 12, 74⟩,
  ⟨140, 4, 10, 12, 54⟩,
  ⟨140, 8, 10, 12, 54⟩,
  ⟨140, 128, 10, 12, 42⟩,
  ⟨140, 132, 10, 14, 52⟩,
  ⟨140, 136, 10, 14, 52⟩,
  ⟨141, 1, 10, 8, 60⟩,
  ⟨141, 4, 10, 10, 60⟩,
  ⟨141, 5, 10, 10, 82⟩,
  ⟨141, 8, 10, 10, 60⟩,
  ⟨141, 9, 10, 10, 82⟩,
  ⟨141, 128, 10, 12, 48⟩,
  ⟨141, 129, 10, 12, 70⟩,
  ⟨141, 132, 10, 12, 70⟩,
  ⟨141, 133, 10, 12, 74⟩,
  ⟨141, 136, 10, 12, 70⟩,
  ⟨141, 137, 10, 12, 74⟩,
  ⟨142, 2, 10, 10, 52⟩,
  ⟨142, 4, 10, 12, 50⟩,
  ⟨142, 8, 10, 10, 52⟩,
  ⟨142, 10, 10, 12, 72⟩,
  ⟨142, 128, 10, 12, 50⟩,
  ⟨142, 130, 10, 12, 72⟩,
  ⟨142, 132, 10, 12, 72⟩,
  ⟨142, 136, 10, 12, 72⟩,
  ⟨142, 138, 10, 12, 76⟩,
  ⟨143, 1, 10, 8, 56⟩,
  ⟨143, 2, 10, 10, 56⟩,
  ⟨143, 4, 10, 10, 56⟩,
  ⟨143, 5, 10, 10, 88⟩,
  ⟨143, 8, 10, 8, 56⟩,
  ⟨143, 9, 10, 10, 88⟩,
  ⟨143, 10, 10, 10, 88⟩,
  ⟨143, 128, 10, 10, 56⟩,
  ⟨143, 129, 10, 10, 88⟩,
  ⟨143, 130, 10, 12, 88⟩,
  ⟨143, 132, 10, 12, 88⟩,
  ⟨143, 133, 10, 12, 102⟩,
  ⟨143, 136, 10, 10, 88⟩,
  ⟨143, 137, 10, 12, 102⟩,
  ⟨143, 138, 10, 12, 102⟩,
  ⟨144, 16, 10, 12, 66⟩,
  ⟨144, 128, 10, 14, 28⟩,
  ⟨144, 144, 0, 14, 28⟩,
  ⟨145, 1, 10, 12, 54⟩,
  ⟨145, 16, 10, 12, 54⟩,
  ⟨145, 128, 10, 12, 42⟩,
  ⟨145, 129, 10, 14, 52⟩,
  ⟨145, 144, 10, 14, 52⟩]

theorem erdos1011PriceS10A7L5EdgeRange136Keys : erdos1011PriceS10A7L5EdgeRange136Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange136Domain 136 10 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange136Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange136Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange136 {R J : Nat}
    (hR : 136 ≤ R ∧ R < 146) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange136Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange136Keys erdos1011PriceS10A7L5EdgeRange136Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange136
