import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange431Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange431Table : List Erdos1011PriceWitness := [
  ⟨431, 1, 6, 4, 52⟩,
  ⟨431, 2, 6, 6, 52⟩,
  ⟨431, 4, 6, 6, 52⟩,
  ⟨431, 5, 6, 6, 84⟩,
  ⟨431, 8, 6, 4, 52⟩,
  ⟨431, 9, 6, 6, 84⟩,
  ⟨431, 10, 6, 6, 84⟩,
  ⟨431, 32, 6, 6, 52⟩,
  ⟨431, 33, 6, 6, 84⟩,
  ⟨431, 34, 6, 8, 84⟩,
  ⟨431, 36, 6, 8, 84⟩,
  ⟨431, 37, 6, 8, 106⟩,
  ⟨431, 40, 6, 6, 84⟩,
  ⟨431, 41, 6, 8, 106⟩,
  ⟨431, 42, 6, 8, 106⟩,
  ⟨431, 128, 6, 6, 52⟩,
  ⟨431, 129, 6, 6, 84⟩,
  ⟨431, 130, 6, 8, 84⟩,
  ⟨431, 132, 6, 8, 84⟩,
  ⟨431, 133, 6, 8, 106⟩,
  ⟨431, 136, 6, 6, 84⟩,
  ⟨431, 137, 6, 8, 106⟩,
  ⟨431, 138, 6, 8, 106⟩,
  ⟨431, 160, 6, 8, 84⟩,
  ⟨431, 161, 6, 8, 106⟩,
  ⟨431, 162, 4, 10, 106⟩,
  ⟨431, 164, 4, 10, 106⟩,
  ⟨431, 165, 4, 10, 116⟩,
  ⟨431, 168, 6, 8, 106⟩,
  ⟨431, 169, 5, 10, 120⟩,
  ⟨431, 170, 4, 10, 116⟩,
  ⟨431, 256, 6, 6, 52⟩,
  ⟨431, 257, 6, 6, 84⟩,
  ⟨431, 258, 6, 8, 84⟩,
  ⟨431, 260, 6, 8, 84⟩,
  ⟨431, 261, 6, 8, 106⟩,
  ⟨431, 264, 6, 6, 84⟩,
  ⟨431, 265, 6, 8, 106⟩,
  ⟨431, 266, 6, 8, 106⟩,
  ⟨431, 288, 6, 8, 84⟩,
  ⟨431, 289, 6, 8, 106⟩,
  ⟨431, 290, 4, 10, 106⟩,
  ⟨431, 292, 4, 10, 106⟩,
  ⟨431, 293, 4, 10, 116⟩,
  ⟨431, 296, 6, 8, 106⟩,
  ⟨431, 297, 5, 10, 120⟩,
  ⟨431, 298, 4, 10, 116⟩,
  ⟨431, 384, 6, 8, 84⟩,
  ⟨431, 385, 6, 8, 106⟩,
  ⟨431, 386, 4, 10, 106⟩,
  ⟨431, 388, 4, 10, 106⟩,
  ⟨431, 389, 4, 10, 116⟩,
  ⟨431, 392, 6, 8, 106⟩,
  ⟨431, 393, 5, 10, 120⟩,
  ⟨431, 394, 4, 10, 116⟩,
  ⟨431, 416, 4, 10, 104⟩,
  ⟨431, 417, 4, 10, 114⟩,
  ⟨431, 418, 4, 12, 110⟩,
  ⟨431, 420, 4, 12, 110⟩,
  ⟨431, 421, 4, 12, 112⟩,
  ⟨431, 424, 4, 10, 114⟩,
  ⟨431, 425, 4, 12, 120⟩,
  ⟨431, 426, 4, 12, 112⟩,
  ⟨432, 16, 10, 8, 38⟩,
  ⟨432, 32, 10, 10, 40⟩,
  ⟨432, 48, 10, 10, 60⟩,
  ⟨432, 128, 10, 10, 40⟩,
  ⟨432, 144, 10, 10, 60⟩,
  ⟨432, 160, 8, 12, 62⟩,
  ⟨432, 176, 8, 12, 66⟩,
  ⟨432, 256, 10, 10, 40⟩,
  ⟨432, 272, 10, 10, 60⟩,
  ⟨432, 288, 8, 12, 62⟩,
  ⟨432, 304, 8, 12, 66⟩,
  ⟨432, 384, 8, 12, 62⟩,
  ⟨432, 400, 8, 12, 66⟩,
  ⟨432, 416, 6, 12, 58⟩,
  ⟨432, 432, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L5StarRange431Keys : erdos1011PriceS10A6L5StarRange431Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange431Domain 431 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange431Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange431Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange431 {R J : Nat}
    (hR : 431 ≤ R ∧ R < 433) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange431Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange431Keys erdos1011PriceS10A6L5StarRange431Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange431
