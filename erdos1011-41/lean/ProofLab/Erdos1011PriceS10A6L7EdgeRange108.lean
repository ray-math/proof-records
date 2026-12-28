import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange108Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange108Table : List Erdos1011PriceWitness := [
  ⟨108, 4, 10, 10, 44⟩,
  ⟨108, 8, 10, 10, 44⟩,
  ⟨108, 32, 10, 10, 44⟩,
  ⟨108, 36, 10, 10, 66⟩,
  ⟨108, 40, 10, 10, 68⟩,
  ⟨108, 64, 10, 10, 44⟩,
  ⟨108, 68, 8, 12, 64⟩,
  ⟨108, 72, 10, 10, 66⟩,
  ⟨109, 1, 10, 8, 52⟩,
  ⟨109, 4, 10, 8, 52⟩,
  ⟨109, 5, 10, 10, 84⟩,
  ⟨109, 8, 10, 8, 52⟩,
  ⟨109, 9, 10, 10, 82⟩,
  ⟨109, 32, 10, 8, 52⟩,
  ⟨109, 33, 10, 10, 82⟩,
  ⟨109, 36, 10, 10, 82⟩,
  ⟨109, 37, 10, 10, 96⟩,
  ⟨109, 40, 10, 10, 84⟩,
  ⟨109, 41, 10, 10, 96⟩,
  ⟨109, 64, 8, 10, 52⟩,
  ⟨109, 68, 8, 10, 78⟩,
  ⟨109, 72, 8, 10, 78⟩,
  ⟨110, 2, 10, 8, 52⟩,
  ⟨110, 4, 8, 10, 52⟩,
  ⟨110, 8, 10, 8, 52⟩,
  ⟨110, 10, 10, 10, 82⟩,
  ⟨110, 32, 10, 8, 52⟩,
  ⟨110, 34, 10, 10, 82⟩,
  ⟨110, 36, 8, 10, 78⟩,
  ⟨110, 40, 10, 10, 84⟩,
  ⟨110, 42, 10, 10, 96⟩,
  ⟨110, 64, 10, 8, 52⟩,
  ⟨110, 66, 10, 10, 84⟩,
  ⟨110, 68, 8, 10, 78⟩,
  ⟨110, 72, 10, 10, 82⟩,
  ⟨110, 74, 10, 10, 96⟩,
  ⟨111, 1, 8, 8, 56⟩,
  ⟨111, 2, 8, 8, 56⟩,
  ⟨111, 4, 8, 8, 56⟩,
  ⟨111, 5, 8, 10, 90⟩,
  ⟨111, 8, 8, 6, 56⟩,
  ⟨111, 9, 8, 8, 90⟩,
  ⟨111, 10, 8, 8, 90⟩,
  ⟨111, 32, 8, 6, 56⟩,
  ⟨111, 33, 8, 8, 90⟩,
  ⟨111, 34, 8, 8, 90⟩,
  ⟨111, 36, 8, 8, 90⟩,
  ⟨111, 37, 8, 10, 110⟩,
  ⟨111, 40, 8, 8, 90⟩,
  ⟨111, 41, 8, 10, 110⟩,
  ⟨111, 42, 8, 10, 110⟩,
  ⟨111, 64, 8, 8, 56⟩,
  ⟨111, 66, 8, 10, 90⟩,
  ⟨111, 68, 8, 10, 90⟩,
  ⟨111, 72, 8, 8, 90⟩,
  ⟨111, 74, 8, 10, 110⟩,
  ⟨112, 16, 10, 10, 40⟩,
  ⟨112, 32, 10, 12, 36⟩,
  ⟨112, 64, 10, 10, 40⟩,
  ⟨112, 80, 10, 12, 50⟩,
  ⟨113, 1, 10, 10, 44⟩,
  ⟨113, 16, 10, 10, 44⟩,
  ⟨113, 17, 10, 10, 66⟩,
  ⟨113, 32, 10, 10, 44⟩,
  ⟨113, 33, 10, 12, 66⟩,
  ⟨113, 64, 10, 10, 44⟩,
  ⟨113, 80, 10, 12, 66⟩,
  ⟨114, 2, 10, 8, 46⟩,
  ⟨114, 16, 10, 10, 46⟩,
  ⟨114, 18, 10, 10, 66⟩,
  ⟨114, 32, 10, 12, 44⟩,
  ⟨114, 34, 10, 12, 66⟩,
  ⟨114, 64, 10, 10, 46⟩,
  ⟨114, 66, 10, 10, 68⟩,
  ⟨114, 80, 10, 10, 68⟩,
  ⟨114, 82, 10, 12, 70⟩]

theorem erdos1011PriceS10A6L7EdgeRange108Keys : erdos1011PriceS10A6L7EdgeRange108Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange108Domain 108 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange108Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange108Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange108 {R J : Nat}
    (hR : 108 ≤ R ∧ R < 115) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange108Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange108Keys erdos1011PriceS10A6L7EdgeRange108Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange108
