import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange109Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange109Table : List Erdos1011PriceWitness := [
  ⟨109, 1, 10, 6, 52⟩,
  ⟨109, 4, 10, 8, 54⟩,
  ⟨109, 5, 10, 8, 84⟩,
  ⟨109, 8, 10, 8, 54⟩,
  ⟨109, 9, 10, 8, 84⟩,
  ⟨109, 32, 10, 10, 54⟩,
  ⟨109, 33, 10, 10, 84⟩,
  ⟨109, 36, 10, 10, 86⟩,
  ⟨109, 37, 10, 10, 98⟩,
  ⟨109, 40, 10, 10, 86⟩,
  ⟨109, 41, 10, 10, 98⟩,
  ⟨109, 64, 10, 10, 54⟩,
  ⟨109, 65, 10, 10, 84⟩,
  ⟨109, 68, 10, 10, 86⟩,
  ⟨109, 69, 10, 10, 98⟩,
  ⟨109, 72, 10, 10, 86⟩,
  ⟨109, 73, 10, 10, 98⟩,
  ⟨109, 96, 8, 12, 76⟩,
  ⟨109, 97, 8, 12, 88⟩,
  ⟨109, 100, 6, 12, 86⟩,
  ⟨109, 101, 8, 12, 82⟩,
  ⟨109, 104, 6, 12, 86⟩,
  ⟨109, 105, 8, 12, 82⟩,
  ⟨110, 2, 10, 8, 50⟩,
  ⟨110, 4, 10, 10, 50⟩,
  ⟨110, 8, 10, 8, 50⟩,
  ⟨110, 10, 8, 10, 80⟩,
  ⟨110, 32, 10, 10, 50⟩,
  ⟨110, 34, 8, 10, 80⟩,
  ⟨110, 36, 8, 10, 80⟩,
  ⟨110, 40, 8, 10, 80⟩,
  ⟨110, 42, 8, 10, 92⟩,
  ⟨110, 64, 10, 10, 50⟩,
  ⟨110, 66, 8, 10, 80⟩,
  ⟨110, 68, 8, 10, 80⟩,
  ⟨110, 72, 8, 10, 80⟩,
  ⟨110, 74, 8, 10, 92⟩,
  ⟨110, 96, 8, 10, 80⟩,
  ⟨110, 98, 8, 12, 90⟩,
  ⟨110, 100, 8, 12, 88⟩,
  ⟨110, 104, 8, 12, 90⟩,
  ⟨110, 106, 8, 12, 84⟩,
  ⟨111, 1, 8, 6, 56⟩,
  ⟨111, 2, 8, 8, 56⟩,
  ⟨111, 4, 8, 8, 56⟩,
  ⟨111, 5, 8, 8, 90⟩,
  ⟨111, 8, 8, 6, 56⟩,
  ⟨111, 9, 8, 8, 90⟩,
  ⟨111, 10, 8, 8, 90⟩,
  ⟨111, 32, 8, 8, 56⟩,
  ⟨111, 33, 8, 8, 90⟩,
  ⟨111, 34, 8, 10, 90⟩,
  ⟨111, 36, 8, 10, 90⟩,
  ⟨111, 37, 8, 10, 110⟩,
  ⟨111, 40, 8, 8, 90⟩,
  ⟨111, 41, 8, 10, 110⟩,
  ⟨111, 42, 8, 10, 110⟩,
  ⟨111, 64, 8, 8, 56⟩,
  ⟨111, 65, 8, 8, 90⟩,
  ⟨111, 66, 8, 10, 90⟩,
  ⟨111, 68, 8, 10, 90⟩,
  ⟨111, 69, 8, 10, 110⟩,
  ⟨111, 72, 8, 8, 90⟩,
  ⟨111, 73, 8, 10, 110⟩,
  ⟨111, 74, 8, 10, 110⟩,
  ⟨111, 96, 8, 10, 90⟩,
  ⟨111, 97, 8, 10, 110⟩,
  ⟨111, 98, 6, 12, 106⟩,
  ⟨111, 100, 6, 12, 106⟩,
  ⟨111, 101, 6, 12, 110⟩,
  ⟨111, 104, 8, 10, 110⟩,
  ⟨111, 105, 8, 12, 116⟩,
  ⟨111, 106, 6, 12, 110⟩,
  ⟨112, 16, 10, 10, 42⟩,
  ⟨112, 32, 10, 12, 38⟩,
  ⟨112, 48, 10, 12, 50⟩,
  ⟨112, 64, 10, 12, 38⟩,
  ⟨112, 80, 10, 12, 50⟩,
  ⟨112, 96, 8, 12, 44⟩,
  ⟨112, 112, 0, 12, 36⟩]

theorem erdos1011PriceS10A6L5StarRange109Keys : erdos1011PriceS10A6L5StarRange109Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange109Domain 109 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange109Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange109Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange109 {R J : Nat}
    (hR : 109 ≤ R ∧ R < 113) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange109Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange109Keys erdos1011PriceS10A6L5StarRange109Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange109
