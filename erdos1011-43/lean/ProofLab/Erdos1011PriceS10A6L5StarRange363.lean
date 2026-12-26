import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange363Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange363Table : List Erdos1011PriceWitness := [
  ⟨363, 1, 8, 6, 54⟩,
  ⟨363, 2, 8, 6, 54⟩,
  ⟨363, 8, 8, 4, 52⟩,
  ⟨363, 9, 8, 6, 86⟩,
  ⟨363, 10, 8, 6, 86⟩,
  ⟨363, 32, 8, 8, 54⟩,
  ⟨363, 33, 8, 8, 88⟩,
  ⟨363, 34, 8, 8, 88⟩,
  ⟨363, 40, 8, 8, 86⟩,
  ⟨363, 41, 8, 8, 106⟩,
  ⟨363, 42, 8, 8, 106⟩,
  ⟨363, 64, 8, 8, 54⟩,
  ⟨363, 65, 8, 8, 88⟩,
  ⟨363, 66, 8, 8, 88⟩,
  ⟨363, 72, 8, 8, 86⟩,
  ⟨363, 73, 8, 8, 106⟩,
  ⟨363, 74, 8, 8, 106⟩,
  ⟨363, 96, 6, 10, 86⟩,
  ⟨363, 97, 6, 10, 102⟩,
  ⟨363, 98, 6, 10, 102⟩,
  ⟨363, 104, 6, 10, 102⟩,
  ⟨363, 105, 6, 10, 108⟩,
  ⟨363, 106, 6, 10, 108⟩,
  ⟨363, 256, 8, 8, 54⟩,
  ⟨363, 257, 8, 8, 88⟩,
  ⟨363, 258, 8, 8, 88⟩,
  ⟨363, 264, 8, 8, 86⟩,
  ⟨363, 265, 8, 8, 106⟩,
  ⟨363, 266, 8, 8, 106⟩,
  ⟨363, 288, 6, 10, 86⟩,
  ⟨363, 289, 6, 10, 102⟩,
  ⟨363, 290, 6, 10, 102⟩,
  ⟨363, 296, 6, 10, 102⟩,
  ⟨363, 297, 6, 10, 108⟩,
  ⟨363, 298, 6, 10, 108⟩,
  ⟨363, 320, 6, 10, 86⟩,
  ⟨363, 321, 6, 10, 102⟩,
  ⟨363, 322, 6, 10, 102⟩,
  ⟨363, 328, 6, 10, 102⟩,
  ⟨363, 329, 6, 10, 108⟩,
  ⟨363, 330, 6, 10, 108⟩,
  ⟨363, 352, 4, 12, 94⟩,
  ⟨363, 353, 4, 12, 92⟩,
  ⟨363, 354, 4, 12, 92⟩,
  ⟨363, 360, 4, 12, 100⟩,
  ⟨363, 361, 4, 12, 90⟩,
  ⟨363, 362, 4, 12, 90⟩,
  ⟨364, 4, 8, 8, 46⟩,
  ⟨364, 8, 8, 8, 46⟩,
  ⟨364, 32, 8, 8, 46⟩,
  ⟨364, 36, 8, 10, 72⟩,
  ⟨364, 40, 8, 10, 72⟩,
  ⟨364, 64, 8, 8, 46⟩,
  ⟨364, 68, 8, 10, 72⟩,
  ⟨364, 72, 8, 10, 72⟩,
  ⟨364, 96, 8, 10, 72⟩,
  ⟨364, 100, 8, 10, 86⟩,
  ⟨364, 104, 8, 10, 86⟩,
  ⟨364, 256, 8, 8, 46⟩,
  ⟨364, 260, 8, 10, 72⟩,
  ⟨364, 264, 8, 10, 72⟩,
  ⟨364, 288, 8, 10, 72⟩,
  ⟨364, 292, 8, 10, 86⟩,
  ⟨364, 296, 8, 10, 86⟩,
  ⟨364, 320, 8, 10, 72⟩,
  ⟨364, 324, 8, 10, 86⟩,
  ⟨364, 328, 8, 10, 86⟩,
  ⟨364, 352, 6, 12, 80⟩,
  ⟨364, 356, 6, 12, 76⟩,
  ⟨364, 360, 6, 12, 76⟩]

theorem erdos1011PriceS10A6L5StarRange363Keys : erdos1011PriceS10A6L5StarRange363Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange363Domain 363 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange363Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange363Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange363 {R J : Nat}
    (hR : 363 ≤ R ∧ R < 365) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange363Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange363Keys erdos1011PriceS10A6L5StarRange363Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange363
