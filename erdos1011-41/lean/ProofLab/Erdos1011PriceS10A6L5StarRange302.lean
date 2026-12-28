import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange302Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange302Table : List Erdos1011PriceWitness := [
  ⟨302, 2, 10, 8, 50⟩,
  ⟨302, 4, 10, 10, 50⟩,
  ⟨302, 8, 10, 8, 50⟩,
  ⟨302, 10, 8, 10, 80⟩,
  ⟨302, 32, 10, 10, 50⟩,
  ⟨302, 34, 8, 10, 80⟩,
  ⟨302, 36, 8, 10, 80⟩,
  ⟨302, 40, 8, 10, 80⟩,
  ⟨302, 42, 8, 10, 92⟩,
  ⟨302, 256, 10, 10, 50⟩,
  ⟨302, 258, 8, 10, 80⟩,
  ⟨302, 260, 8, 10, 80⟩,
  ⟨302, 264, 8, 10, 80⟩,
  ⟨302, 266, 8, 10, 92⟩,
  ⟨302, 288, 8, 10, 80⟩,
  ⟨302, 290, 8, 12, 90⟩,
  ⟨302, 292, 8, 12, 88⟩,
  ⟨302, 296, 8, 12, 90⟩,
  ⟨302, 298, 8, 12, 84⟩,
  ⟨303, 1, 8, 6, 56⟩,
  ⟨303, 2, 8, 8, 56⟩,
  ⟨303, 4, 8, 8, 56⟩,
  ⟨303, 5, 8, 8, 90⟩,
  ⟨303, 8, 8, 6, 56⟩,
  ⟨303, 9, 8, 8, 90⟩,
  ⟨303, 10, 8, 8, 90⟩,
  ⟨303, 32, 8, 8, 56⟩,
  ⟨303, 33, 8, 8, 90⟩,
  ⟨303, 34, 8, 10, 90⟩,
  ⟨303, 36, 8, 10, 90⟩,
  ⟨303, 37, 8, 10, 110⟩,
  ⟨303, 40, 8, 8, 90⟩,
  ⟨303, 41, 8, 10, 110⟩,
  ⟨303, 42, 8, 10, 110⟩,
  ⟨303, 256, 8, 8, 56⟩,
  ⟨303, 257, 8, 8, 90⟩,
  ⟨303, 258, 8, 10, 90⟩,
  ⟨303, 260, 8, 10, 90⟩,
  ⟨303, 261, 8, 10, 110⟩,
  ⟨303, 264, 8, 8, 90⟩,
  ⟨303, 265, 8, 10, 110⟩,
  ⟨303, 266, 8, 10, 110⟩,
  ⟨303, 288, 8, 10, 90⟩,
  ⟨303, 289, 8, 10, 110⟩,
  ⟨303, 290, 6, 12, 106⟩,
  ⟨303, 292, 6, 12, 106⟩,
  ⟨303, 293, 6, 12, 110⟩,
  ⟨303, 296, 8, 10, 110⟩,
  ⟨303, 297, 8, 12, 116⟩,
  ⟨303, 298, 6, 12, 110⟩,
  ⟨304, 16, 10, 10, 42⟩,
  ⟨304, 32, 10, 12, 38⟩,
  ⟨304, 48, 10, 12, 50⟩,
  ⟨304, 256, 10, 12, 38⟩,
  ⟨304, 272, 10, 12, 50⟩,
  ⟨304, 288, 8, 12, 44⟩,
  ⟨304, 304, 0, 12, 36⟩,
  ⟨305, 1, 10, 10, 44⟩,
  ⟨305, 16, 10, 10, 44⟩,
  ⟨305, 32, 10, 10, 44⟩,
  ⟨305, 33, 10, 12, 66⟩,
  ⟨305, 48, 10, 12, 66⟩,
  ⟨305, 256, 10, 10, 44⟩,
  ⟨305, 257, 10, 12, 66⟩,
  ⟨305, 272, 10, 12, 66⟩,
  ⟨305, 288, 8, 12, 64⟩,
  ⟨305, 289, 8, 12, 64⟩,
  ⟨305, 304, 8, 12, 64⟩]

theorem erdos1011PriceS10A6L5StarRange302Keys : erdos1011PriceS10A6L5StarRange302Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange302Domain 302 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange302Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange302Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange302 {R J : Nat}
    (hR : 302 ≤ R ∧ R < 306) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange302Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange302Keys erdos1011PriceS10A6L5StarRange302Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange302
