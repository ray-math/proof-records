import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange401Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange401Table : List Erdos1011PriceWitness := [
  ⟨401, 1, 10, 8, 38⟩,
  ⟨401, 16, 10, 8, 38⟩,
  ⟨401, 17, 8, 8, 56⟩,
  ⟨401, 128, 8, 10, 38⟩,
  ⟨401, 129, 8, 10, 56⟩,
  ⟨401, 144, 8, 10, 56⟩,
  ⟨401, 145, 8, 10, 58⟩,
  ⟨401, 256, 8, 10, 38⟩,
  ⟨401, 257, 8, 10, 56⟩,
  ⟨401, 272, 8, 10, 56⟩,
  ⟨401, 273, 8, 10, 58⟩,
  ⟨401, 384, 6, 10, 56⟩,
  ⟨401, 385, 6, 12, 58⟩,
  ⟨401, 400, 6, 12, 58⟩,
  ⟨401, 401, 0, 12, 48⟩,
  ⟨402, 2, 10, 8, 38⟩,
  ⟨402, 16, 10, 8, 38⟩,
  ⟨402, 18, 8, 8, 56⟩,
  ⟨402, 128, 8, 10, 38⟩,
  ⟨402, 130, 8, 10, 56⟩,
  ⟨402, 144, 8, 10, 56⟩,
  ⟨402, 146, 8, 10, 58⟩,
  ⟨402, 256, 8, 10, 38⟩,
  ⟨402, 258, 8, 10, 56⟩,
  ⟨402, 272, 8, 10, 56⟩,
  ⟨402, 274, 8, 10, 58⟩,
  ⟨402, 384, 6, 10, 56⟩,
  ⟨402, 386, 6, 12, 58⟩,
  ⟨402, 400, 6, 12, 58⟩,
  ⟨402, 402, 0, 12, 48⟩,
  ⟨403, 1, 8, 8, 40⟩,
  ⟨403, 2, 8, 8, 40⟩,
  ⟨403, 16, 8, 6, 40⟩,
  ⟨403, 17, 8, 8, 64⟩,
  ⟨403, 18, 8, 8, 64⟩,
  ⟨403, 128, 8, 8, 40⟩,
  ⟨403, 129, 8, 8, 68⟩,
  ⟨403, 130, 8, 8, 68⟩,
  ⟨403, 144, 8, 8, 66⟩,
  ⟨403, 145, 6, 10, 78⟩,
  ⟨403, 146, 6, 10, 78⟩,
  ⟨403, 256, 8, 8, 40⟩,
  ⟨403, 257, 8, 8, 68⟩,
  ⟨403, 258, 8, 8, 68⟩,
  ⟨403, 272, 8, 8, 66⟩,
  ⟨403, 273, 6, 10, 78⟩,
  ⟨403, 274, 6, 10, 78⟩,
  ⟨403, 384, 6, 10, 66⟩,
  ⟨403, 385, 6, 10, 76⟩,
  ⟨403, 386, 6, 10, 76⟩,
  ⟨403, 400, 6, 10, 76⟩,
  ⟨403, 401, 6, 10, 76⟩,
  ⟨403, 402, 6, 10, 76⟩,
  ⟨404, 4, 10, 6, 38⟩,
  ⟨404, 16, 10, 6, 38⟩,
  ⟨404, 20, 10, 8, 56⟩,
  ⟨404, 128, 8, 10, 40⟩,
  ⟨404, 132, 8, 10, 58⟩,
  ⟨404, 144, 8, 10, 58⟩,
  ⟨404, 148, 8, 10, 60⟩,
  ⟨404, 256, 8, 10, 40⟩,
  ⟨404, 260, 8, 10, 58⟩,
  ⟨404, 272, 8, 10, 58⟩,
  ⟨404, 276, 8, 10, 60⟩,
  ⟨404, 384, 6, 12, 52⟩,
  ⟨404, 388, 6, 12, 56⟩,
  ⟨404, 400, 6, 12, 56⟩,
  ⟨404, 404, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L7EdgeRange401Keys : erdos1011PriceS10A6L7EdgeRange401Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange401Domain 401 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange401Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange401Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange401 {R J : Nat}
    (hR : 401 ≤ R ∧ R < 405) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange401Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange401Keys erdos1011PriceS10A6L7EdgeRange401Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange401
