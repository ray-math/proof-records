import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange443Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange443Table : List Erdos1011PriceWitness := [
  ⟨443, 1, 6, 6, 52⟩,
  ⟨443, 2, 6, 4, 52⟩,
  ⟨443, 8, 6, 4, 52⟩,
  ⟨443, 9, 6, 6, 84⟩,
  ⟨443, 10, 6, 6, 84⟩,
  ⟨443, 16, 6, 6, 52⟩,
  ⟨443, 18, 6, 6, 84⟩,
  ⟨443, 32, 6, 6, 52⟩,
  ⟨443, 33, 6, 8, 84⟩,
  ⟨443, 34, 6, 6, 84⟩,
  ⟨443, 40, 6, 6, 84⟩,
  ⟨443, 41, 6, 8, 106⟩,
  ⟨443, 42, 6, 8, 106⟩,
  ⟨443, 48, 6, 8, 84⟩,
  ⟨443, 50, 6, 8, 106⟩,
  ⟨443, 128, 6, 6, 52⟩,
  ⟨443, 129, 6, 8, 84⟩,
  ⟨443, 130, 6, 6, 84⟩,
  ⟨443, 136, 6, 6, 84⟩,
  ⟨443, 137, 6, 8, 106⟩,
  ⟨443, 138, 6, 8, 106⟩,
  ⟨443, 144, 6, 8, 84⟩,
  ⟨443, 146, 6, 8, 106⟩,
  ⟨443, 160, 6, 8, 84⟩,
  ⟨443, 161, 4, 10, 106⟩,
  ⟨443, 162, 6, 8, 106⟩,
  ⟨443, 168, 6, 8, 106⟩,
  ⟨443, 169, 4, 10, 116⟩,
  ⟨443, 170, 5, 10, 120⟩,
  ⟨443, 176, 4, 10, 106⟩,
  ⟨443, 178, 4, 10, 116⟩,
  ⟨443, 256, 6, 6, 52⟩,
  ⟨443, 257, 6, 8, 84⟩,
  ⟨443, 258, 6, 6, 84⟩,
  ⟨443, 264, 6, 6, 84⟩,
  ⟨443, 265, 6, 8, 106⟩,
  ⟨443, 266, 6, 8, 106⟩,
  ⟨443, 272, 6, 8, 84⟩,
  ⟨443, 274, 6, 8, 106⟩,
  ⟨443, 288, 6, 8, 84⟩,
  ⟨443, 289, 4, 10, 106⟩,
  ⟨443, 290, 6, 8, 106⟩,
  ⟨443, 296, 6, 8, 106⟩,
  ⟨443, 297, 4, 10, 116⟩,
  ⟨443, 298, 5, 10, 120⟩,
  ⟨443, 304, 4, 10, 106⟩,
  ⟨443, 306, 4, 10, 116⟩,
  ⟨443, 384, 6, 8, 84⟩,
  ⟨443, 385, 4, 10, 106⟩,
  ⟨443, 386, 6, 8, 106⟩,
  ⟨443, 392, 6, 8, 106⟩,
  ⟨443, 393, 4, 10, 116⟩,
  ⟨443, 394, 5, 10, 120⟩,
  ⟨443, 400, 4, 10, 106⟩,
  ⟨443, 402, 4, 10, 116⟩,
  ⟨443, 416, 4, 10, 104⟩,
  ⟨443, 417, 4, 12, 110⟩,
  ⟨443, 418, 4, 10, 114⟩,
  ⟨443, 424, 4, 10, 114⟩,
  ⟨443, 425, 4, 12, 112⟩,
  ⟨443, 426, 4, 12, 120⟩,
  ⟨443, 432, 4, 12, 110⟩,
  ⟨443, 434, 4, 12, 112⟩]

theorem erdos1011PriceS10A6L5StarRange443Keys : erdos1011PriceS10A6L5StarRange443Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange443Domain 443 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange443Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange443Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange443 {R J : Nat}
    (hR : 443 ≤ R ∧ R < 444) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange443Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange443Keys erdos1011PriceS10A6L5StarRange443Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange443
