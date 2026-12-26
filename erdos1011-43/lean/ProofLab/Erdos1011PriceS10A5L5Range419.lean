import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range419Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range419Table : List Erdos1011PriceWitness := [
  ⟨419, 1, 8, 8, 46⟩,
  ⟨419, 2, 8, 8, 46⟩,
  ⟨419, 32, 8, 8, 46⟩,
  ⟨419, 33, 8, 10, 72⟩,
  ⟨419, 34, 8, 10, 72⟩,
  ⟨419, 128, 8, 8, 46⟩,
  ⟨419, 129, 8, 10, 72⟩,
  ⟨419, 130, 8, 10, 72⟩,
  ⟨419, 160, 8, 10, 70⟩,
  ⟨419, 161, 8, 10, 80⟩,
  ⟨419, 162, 8, 10, 80⟩,
  ⟨419, 256, 8, 8, 46⟩,
  ⟨419, 257, 8, 10, 72⟩,
  ⟨419, 258, 8, 10, 72⟩,
  ⟨419, 288, 8, 10, 70⟩,
  ⟨419, 289, 8, 10, 80⟩,
  ⟨419, 290, 8, 10, 80⟩,
  ⟨419, 384, 8, 10, 70⟩,
  ⟨419, 385, 8, 10, 80⟩,
  ⟨419, 386, 8, 10, 80⟩,
  ⟨419, 416, 6, 10, 74⟩,
  ⟨419, 417, 6, 10, 68⟩,
  ⟨419, 418, 6, 10, 68⟩,
  ⟨420, 4, 10, 8, 38⟩,
  ⟨420, 32, 10, 10, 40⟩,
  ⟨420, 36, 10, 10, 60⟩,
  ⟨420, 128, 10, 10, 40⟩,
  ⟨420, 132, 10, 10, 60⟩,
  ⟨420, 160, 8, 10, 58⟩,
  ⟨420, 164, 8, 10, 60⟩,
  ⟨420, 256, 10, 10, 40⟩,
  ⟨420, 260, 10, 10, 60⟩,
  ⟨420, 288, 8, 10, 58⟩,
  ⟨420, 292, 8, 10, 60⟩,
  ⟨420, 384, 8, 10, 58⟩,
  ⟨420, 388, 8, 10, 60⟩,
  ⟨420, 416, 6, 10, 52⟩,
  ⟨420, 420, 0, 10, 40⟩,
  ⟨421, 1, 10, 6, 48⟩,
  ⟨421, 4, 10, 6, 48⟩,
  ⟨421, 5, 8, 8, 76⟩,
  ⟨421, 32, 8, 10, 50⟩,
  ⟨421, 33, 8, 10, 76⟩,
  ⟨421, 36, 8, 10, 76⟩,
  ⟨421, 37, 8, 10, 86⟩,
  ⟨421, 128, 8, 10, 50⟩,
  ⟨421, 129, 8, 10, 76⟩,
  ⟨421, 132, 8, 10, 76⟩,
  ⟨421, 133, 8, 10, 86⟩,
  ⟨421, 160, 8, 10, 72⟩,
  ⟨421, 161, 8, 10, 82⟩,
  ⟨421, 164, 8, 10, 82⟩,
  ⟨421, 165, 8, 10, 76⟩,
  ⟨421, 256, 8, 10, 50⟩,
  ⟨421, 257, 8, 10, 76⟩,
  ⟨421, 260, 8, 10, 76⟩,
  ⟨421, 261, 8, 10, 86⟩,
  ⟨421, 288, 8, 10, 72⟩,
  ⟨421, 289, 8, 10, 82⟩,
  ⟨421, 292, 8, 10, 82⟩,
  ⟨421, 293, 8, 10, 76⟩,
  ⟨421, 384, 8, 10, 72⟩,
  ⟨421, 385, 8, 10, 82⟩,
  ⟨421, 388, 8, 10, 82⟩,
  ⟨421, 389, 8, 10, 76⟩,
  ⟨421, 416, 6, 10, 70⟩,
  ⟨421, 417, 4, 10, 66⟩,
  ⟨421, 420, 4, 10, 66⟩,
  ⟨421, 421, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L5Range419Keys : erdos1011PriceS10A5L5Range419Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range419Domain 419 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range419Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range419Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range419 {R J : Nat}
    (hR : 419 ≤ R ∧ R < 422) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range419Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range419Keys erdos1011PriceS10A5L5Range419Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range419
