import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range425Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range425Table : List Erdos1011PriceWitness := [
  ⟨425, 1, 10, 6, 48⟩,
  ⟨425, 8, 10, 6, 48⟩,
  ⟨425, 9, 8, 8, 76⟩,
  ⟨425, 32, 8, 10, 50⟩,
  ⟨425, 33, 8, 10, 76⟩,
  ⟨425, 40, 8, 10, 76⟩,
  ⟨425, 41, 8, 10, 86⟩,
  ⟨425, 128, 8, 10, 50⟩,
  ⟨425, 129, 8, 10, 76⟩,
  ⟨425, 136, 8, 10, 76⟩,
  ⟨425, 137, 8, 10, 86⟩,
  ⟨425, 160, 8, 10, 72⟩,
  ⟨425, 161, 8, 10, 82⟩,
  ⟨425, 168, 8, 10, 82⟩,
  ⟨425, 169, 8, 10, 76⟩,
  ⟨425, 256, 8, 10, 50⟩,
  ⟨425, 257, 8, 10, 76⟩,
  ⟨425, 264, 8, 10, 76⟩,
  ⟨425, 265, 8, 10, 86⟩,
  ⟨425, 288, 8, 10, 72⟩,
  ⟨425, 289, 8, 10, 82⟩,
  ⟨425, 296, 8, 10, 82⟩,
  ⟨425, 297, 8, 10, 76⟩,
  ⟨425, 384, 8, 10, 72⟩,
  ⟨425, 385, 8, 10, 82⟩,
  ⟨425, 392, 8, 10, 82⟩,
  ⟨425, 393, 8, 10, 76⟩,
  ⟨425, 416, 6, 10, 70⟩,
  ⟨425, 417, 4, 10, 66⟩,
  ⟨425, 424, 4, 10, 66⟩,
  ⟨425, 425, 0, 10, 50⟩,
  ⟨426, 2, 10, 6, 48⟩,
  ⟨426, 8, 10, 6, 48⟩,
  ⟨426, 10, 8, 8, 76⟩,
  ⟨426, 32, 8, 10, 50⟩,
  ⟨426, 34, 8, 10, 76⟩,
  ⟨426, 40, 8, 10, 76⟩,
  ⟨426, 42, 8, 10, 86⟩,
  ⟨426, 128, 8, 10, 50⟩,
  ⟨426, 130, 8, 10, 76⟩,
  ⟨426, 136, 8, 10, 76⟩,
  ⟨426, 138, 8, 10, 86⟩,
  ⟨426, 160, 8, 10, 72⟩,
  ⟨426, 162, 8, 10, 82⟩,
  ⟨426, 168, 8, 10, 82⟩,
  ⟨426, 170, 8, 10, 76⟩,
  ⟨426, 256, 8, 10, 50⟩,
  ⟨426, 258, 8, 10, 76⟩,
  ⟨426, 264, 8, 10, 76⟩,
  ⟨426, 266, 8, 10, 86⟩,
  ⟨426, 288, 8, 10, 72⟩,
  ⟨426, 290, 8, 10, 82⟩,
  ⟨426, 296, 8, 10, 82⟩,
  ⟨426, 298, 8, 10, 76⟩,
  ⟨426, 384, 8, 10, 72⟩,
  ⟨426, 386, 8, 10, 82⟩,
  ⟨426, 392, 8, 10, 82⟩,
  ⟨426, 394, 8, 10, 76⟩,
  ⟨426, 416, 6, 10, 70⟩,
  ⟨426, 418, 4, 10, 66⟩,
  ⟨426, 424, 4, 10, 66⟩,
  ⟨426, 426, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L5Range425Keys : erdos1011PriceS10A5L5Range425Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range425Domain 425 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range425Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range425Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range425 {R J : Nat}
    (hR : 425 ≤ R ∧ R < 427) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range425Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range425Keys erdos1011PriceS10A5L5Range425Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range425
