import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange410Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange410Table : List Erdos1011PriceWitness := [
  ⟨410, 2, 8, 6, 42⟩,
  ⟨410, 8, 8, 6, 44⟩,
  ⟨410, 10, 8, 8, 68⟩,
  ⟨410, 16, 8, 8, 44⟩,
  ⟨410, 18, 8, 8, 68⟩,
  ⟨410, 128, 8, 8, 44⟩,
  ⟨410, 130, 8, 8, 68⟩,
  ⟨410, 136, 8, 8, 70⟩,
  ⟨410, 138, 8, 10, 80⟩,
  ⟨410, 144, 8, 10, 70⟩,
  ⟨410, 146, 8, 10, 80⟩,
  ⟨410, 256, 8, 8, 44⟩,
  ⟨410, 258, 8, 8, 68⟩,
  ⟨410, 264, 8, 8, 70⟩,
  ⟨410, 266, 8, 10, 80⟩,
  ⟨410, 272, 8, 10, 70⟩,
  ⟨410, 274, 8, 10, 80⟩,
  ⟨410, 384, 6, 10, 64⟩,
  ⟨410, 386, 6, 10, 74⟩,
  ⟨410, 392, 6, 10, 74⟩,
  ⟨410, 394, 6, 10, 76⟩,
  ⟨410, 400, 6, 10, 74⟩,
  ⟨410, 402, 6, 10, 74⟩,
  ⟨411, 1, 6, 6, 48⟩,
  ⟨411, 2, 8, 6, 46⟩,
  ⟨411, 8, 8, 6, 46⟩,
  ⟨411, 9, 6, 6, 74⟩,
  ⟨411, 10, 6, 6, 76⟩,
  ⟨411, 16, 6, 6, 48⟩,
  ⟨411, 17, 6, 8, 72⟩,
  ⟨411, 18, 6, 6, 74⟩,
  ⟨411, 128, 6, 8, 46⟩,
  ⟨411, 129, 6, 8, 72⟩,
  ⟨411, 130, 6, 8, 72⟩,
  ⟨411, 136, 6, 8, 72⟩,
  ⟨411, 137, 6, 8, 88⟩,
  ⟨411, 138, 6, 8, 90⟩,
  ⟨411, 144, 6, 8, 72⟩,
  ⟨411, 145, 6, 8, 88⟩,
  ⟨411, 146, 6, 8, 88⟩,
  ⟨411, 256, 6, 8, 46⟩,
  ⟨411, 257, 6, 8, 72⟩,
  ⟨411, 258, 6, 8, 72⟩,
  ⟨411, 264, 6, 8, 72⟩,
  ⟨411, 265, 6, 8, 88⟩,
  ⟨411, 266, 6, 8, 90⟩,
  ⟨411, 272, 6, 8, 72⟩,
  ⟨411, 273, 6, 8, 88⟩,
  ⟨411, 274, 6, 8, 88⟩,
  ⟨411, 384, 6, 8, 72⟩,
  ⟨411, 385, 4, 10, 86⟩,
  ⟨411, 386, 6, 10, 88⟩,
  ⟨411, 392, 6, 10, 88⟩,
  ⟨411, 393, 4, 10, 90⟩,
  ⟨411, 394, 4, 10, 96⟩,
  ⟨411, 400, 4, 10, 86⟩,
  ⟨411, 401, 4, 10, 86⟩,
  ⟨411, 402, 4, 10, 90⟩,
  ⟨412, 4, 8, 6, 40⟩,
  ⟨412, 8, 8, 8, 40⟩,
  ⟨412, 16, 8, 6, 40⟩,
  ⟨412, 20, 8, 8, 64⟩,
  ⟨412, 128, 8, 8, 40⟩,
  ⟨412, 132, 8, 8, 66⟩,
  ⟨412, 136, 6, 10, 66⟩,
  ⟨412, 144, 8, 8, 66⟩,
  ⟨412, 148, 6, 10, 78⟩,
  ⟨412, 256, 8, 8, 40⟩,
  ⟨412, 260, 8, 8, 66⟩,
  ⟨412, 264, 6, 10, 66⟩,
  ⟨412, 272, 8, 8, 66⟩,
  ⟨412, 276, 6, 10, 78⟩,
  ⟨412, 384, 6, 10, 66⟩,
  ⟨412, 388, 6, 10, 76⟩,
  ⟨412, 392, 6, 10, 76⟩,
  ⟨412, 400, 6, 10, 76⟩,
  ⟨412, 404, 6, 10, 78⟩]

theorem erdos1011PriceS10A6L7EdgeRange410Keys : erdos1011PriceS10A6L7EdgeRange410Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange410Domain 410 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange410Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange410Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange410 {R J : Nat}
    (hR : 410 ≤ R ∧ R < 413) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange410Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange410Keys erdos1011PriceS10A6L7EdgeRange410Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange410
