import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range401Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range401Table : List Erdos1011PriceWitness := [
  ⟨401, 1, 10, 10, 40⟩,
  ⟨401, 16, 10, 10, 40⟩,
  ⟨401, 128, 10, 10, 40⟩,
  ⟨401, 129, 10, 10, 60⟩,
  ⟨401, 144, 10, 10, 60⟩,
  ⟨401, 256, 10, 10, 40⟩,
  ⟨401, 257, 10, 10, 60⟩,
  ⟨401, 272, 10, 10, 60⟩,
  ⟨401, 384, 8, 10, 60⟩,
  ⟨401, 385, 8, 10, 58⟩,
  ⟨401, 400, 8, 10, 58⟩,
  ⟨402, 2, 10, 8, 40⟩,
  ⟨402, 16, 10, 8, 40⟩,
  ⟨402, 18, 10, 10, 60⟩,
  ⟨402, 128, 10, 10, 40⟩,
  ⟨402, 130, 10, 10, 60⟩,
  ⟨402, 144, 10, 10, 60⟩,
  ⟨402, 146, 10, 10, 60⟩,
  ⟨402, 256, 10, 10, 40⟩,
  ⟨402, 258, 10, 10, 60⟩,
  ⟨402, 272, 10, 10, 60⟩,
  ⟨402, 274, 10, 10, 60⟩,
  ⟨402, 384, 8, 10, 56⟩,
  ⟨402, 386, 8, 10, 56⟩,
  ⟨402, 400, 8, 10, 56⟩,
  ⟨402, 402, 0, 10, 40⟩,
  ⟨403, 1, 10, 10, 50⟩,
  ⟨403, 2, 10, 8, 50⟩,
  ⟨403, 16, 10, 8, 50⟩,
  ⟨403, 18, 8, 10, 80⟩,
  ⟨403, 128, 10, 10, 50⟩,
  ⟨403, 129, 8, 10, 76⟩,
  ⟨403, 130, 8, 10, 78⟩,
  ⟨403, 144, 8, 10, 78⟩,
  ⟨403, 146, 8, 10, 86⟩,
  ⟨403, 256, 10, 10, 50⟩,
  ⟨403, 257, 8, 10, 76⟩,
  ⟨403, 258, 8, 10, 78⟩,
  ⟨403, 272, 8, 10, 78⟩,
  ⟨403, 274, 8, 10, 86⟩,
  ⟨403, 384, 8, 10, 76⟩,
  ⟨403, 385, 8, 10, 82⟩,
  ⟨403, 386, 8, 10, 84⟩,
  ⟨403, 400, 8, 10, 84⟩,
  ⟨403, 402, 8, 10, 76⟩,
  ⟨404, 4, 10, 8, 40⟩,
  ⟨404, 16, 10, 8, 40⟩,
  ⟨404, 20, 10, 10, 60⟩,
  ⟨404, 128, 10, 10, 40⟩,
  ⟨404, 132, 10, 10, 60⟩,
  ⟨404, 144, 10, 10, 60⟩,
  ⟨404, 148, 10, 10, 60⟩,
  ⟨404, 256, 10, 10, 40⟩,
  ⟨404, 260, 10, 10, 60⟩,
  ⟨404, 272, 10, 10, 60⟩,
  ⟨404, 276, 10, 10, 60⟩,
  ⟨404, 384, 8, 10, 56⟩,
  ⟨404, 388, 8, 10, 56⟩,
  ⟨404, 400, 8, 10, 56⟩,
  ⟨404, 404, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range401Keys : erdos1011PriceS10A5L5Range401Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range401Domain 401 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range401Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range401Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range401 {R J : Nat}
    (hR : 401 ≤ R ∧ R < 405) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range401Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range401Keys erdos1011PriceS10A5L5Range401Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range401
