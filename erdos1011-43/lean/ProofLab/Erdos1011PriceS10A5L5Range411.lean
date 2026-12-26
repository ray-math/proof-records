import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range411Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range411Table : List Erdos1011PriceWitness := [
  ⟨411, 1, 8, 8, 56⟩,
  ⟨411, 2, 8, 6, 56⟩,
  ⟨411, 8, 8, 6, 56⟩,
  ⟨411, 9, 8, 8, 90⟩,
  ⟨411, 10, 8, 8, 90⟩,
  ⟨411, 16, 8, 8, 56⟩,
  ⟨411, 18, 8, 8, 90⟩,
  ⟨411, 128, 8, 8, 56⟩,
  ⟨411, 129, 8, 10, 88⟩,
  ⟨411, 130, 8, 8, 90⟩,
  ⟨411, 136, 8, 8, 90⟩,
  ⟨411, 137, 8, 10, 106⟩,
  ⟨411, 138, 8, 10, 108⟩,
  ⟨411, 144, 8, 10, 88⟩,
  ⟨411, 146, 8, 10, 106⟩,
  ⟨411, 256, 8, 8, 56⟩,
  ⟨411, 257, 8, 10, 88⟩,
  ⟨411, 258, 8, 8, 90⟩,
  ⟨411, 264, 8, 8, 90⟩,
  ⟨411, 265, 8, 10, 106⟩,
  ⟨411, 266, 8, 10, 108⟩,
  ⟨411, 272, 8, 10, 88⟩,
  ⟨411, 274, 8, 10, 106⟩,
  ⟨411, 384, 8, 10, 88⟩,
  ⟨411, 385, 6, 10, 100⟩,
  ⟨411, 386, 8, 10, 106⟩,
  ⟨411, 392, 8, 10, 106⟩,
  ⟨411, 393, 6, 10, 102⟩,
  ⟨411, 394, 8, 10, 108⟩,
  ⟨411, 400, 6, 10, 100⟩,
  ⟨411, 402, 6, 10, 102⟩,
  ⟨412, 4, 10, 8, 50⟩,
  ⟨412, 8, 10, 10, 50⟩,
  ⟨412, 16, 10, 8, 50⟩,
  ⟨412, 20, 8, 10, 80⟩,
  ⟨412, 128, 10, 10, 50⟩,
  ⟨412, 132, 8, 10, 78⟩,
  ⟨412, 136, 8, 10, 76⟩,
  ⟨412, 144, 8, 10, 78⟩,
  ⟨412, 148, 8, 10, 86⟩,
  ⟨412, 256, 10, 10, 50⟩,
  ⟨412, 260, 8, 10, 78⟩,
  ⟨412, 264, 8, 10, 76⟩,
  ⟨412, 272, 8, 10, 78⟩,
  ⟨412, 276, 8, 10, 86⟩,
  ⟨412, 384, 8, 10, 76⟩,
  ⟨412, 388, 8, 10, 84⟩,
  ⟨412, 392, 8, 10, 82⟩,
  ⟨412, 400, 8, 10, 84⟩,
  ⟨412, 404, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L5Range411Keys : erdos1011PriceS10A5L5Range411Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range411Domain 411 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range411Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range411Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range411 {R J : Nat}
    (hR : 411 ≤ R ∧ R < 413) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range411Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range411Keys erdos1011PriceS10A5L5Range411Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range411
