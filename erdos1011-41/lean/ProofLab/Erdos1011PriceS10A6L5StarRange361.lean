import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange361Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange361Table : List Erdos1011PriceWitness := [
  ⟨361, 1, 10, 6, 48⟩,
  ⟨361, 8, 10, 6, 48⟩,
  ⟨361, 9, 8, 8, 76⟩,
  ⟨361, 32, 8, 10, 50⟩,
  ⟨361, 33, 8, 10, 76⟩,
  ⟨361, 40, 8, 10, 76⟩,
  ⟨361, 41, 8, 10, 86⟩,
  ⟨361, 64, 8, 10, 50⟩,
  ⟨361, 65, 8, 10, 76⟩,
  ⟨361, 72, 8, 10, 76⟩,
  ⟨361, 73, 8, 10, 86⟩,
  ⟨361, 96, 8, 10, 76⟩,
  ⟨361, 97, 8, 10, 88⟩,
  ⟨361, 104, 8, 10, 88⟩,
  ⟨361, 105, 8, 12, 84⟩,
  ⟨361, 256, 8, 10, 50⟩,
  ⟨361, 257, 8, 10, 76⟩,
  ⟨361, 264, 8, 10, 76⟩,
  ⟨361, 265, 8, 10, 86⟩,
  ⟨361, 288, 8, 10, 76⟩,
  ⟨361, 289, 8, 10, 88⟩,
  ⟨361, 296, 8, 10, 88⟩,
  ⟨361, 297, 8, 12, 84⟩,
  ⟨361, 320, 8, 10, 76⟩,
  ⟨361, 321, 8, 10, 88⟩,
  ⟨361, 328, 8, 10, 88⟩,
  ⟨361, 329, 8, 12, 84⟩,
  ⟨361, 352, 6, 12, 76⟩,
  ⟨361, 353, 4, 12, 74⟩,
  ⟨361, 360, 4, 12, 74⟩,
  ⟨361, 361, 0, 12, 60⟩,
  ⟨362, 2, 10, 6, 48⟩,
  ⟨362, 8, 10, 6, 48⟩,
  ⟨362, 10, 8, 8, 76⟩,
  ⟨362, 32, 8, 10, 50⟩,
  ⟨362, 34, 8, 10, 76⟩,
  ⟨362, 40, 8, 10, 76⟩,
  ⟨362, 42, 8, 10, 86⟩,
  ⟨362, 64, 8, 10, 50⟩,
  ⟨362, 66, 8, 10, 76⟩,
  ⟨362, 72, 8, 10, 76⟩,
  ⟨362, 74, 8, 10, 86⟩,
  ⟨362, 96, 8, 10, 76⟩,
  ⟨362, 98, 8, 10, 88⟩,
  ⟨362, 104, 8, 10, 88⟩,
  ⟨362, 106, 8, 12, 84⟩,
  ⟨362, 256, 8, 10, 50⟩,
  ⟨362, 258, 8, 10, 76⟩,
  ⟨362, 264, 8, 10, 76⟩,
  ⟨362, 266, 8, 10, 86⟩,
  ⟨362, 288, 8, 10, 76⟩,
  ⟨362, 290, 8, 10, 88⟩,
  ⟨362, 296, 8, 10, 88⟩,
  ⟨362, 298, 8, 12, 84⟩,
  ⟨362, 320, 8, 10, 76⟩,
  ⟨362, 322, 8, 10, 88⟩,
  ⟨362, 328, 8, 10, 88⟩,
  ⟨362, 330, 8, 12, 84⟩,
  ⟨362, 352, 6, 12, 76⟩,
  ⟨362, 354, 4, 12, 74⟩,
  ⟨362, 360, 4, 12, 74⟩,
  ⟨362, 362, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L5StarRange361Keys : erdos1011PriceS10A6L5StarRange361Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange361Domain 361 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange361Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange361Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange361 {R J : Nat}
    (hR : 361 ≤ R ∧ R < 363) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange361Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange361Keys erdos1011PriceS10A6L5StarRange361Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange361
