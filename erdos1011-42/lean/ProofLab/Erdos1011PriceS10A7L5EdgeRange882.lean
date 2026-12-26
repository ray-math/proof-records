import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange882Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange882Table : List Erdos1011PriceWitness := [
  ⟨882, 2, 8, 4, 46⟩,
  ⟨882, 16, 8, 4, 46⟩,
  ⟨882, 18, 6, 6, 76⟩,
  ⟨882, 32, 8, 8, 48⟩,
  ⟨882, 34, 6, 8, 76⟩,
  ⟨882, 48, 6, 8, 76⟩,
  ⟨882, 50, 6, 8, 90⟩,
  ⟨882, 64, 8, 8, 48⟩,
  ⟨882, 66, 6, 8, 76⟩,
  ⟨882, 80, 6, 8, 76⟩,
  ⟨882, 82, 6, 8, 90⟩,
  ⟨882, 96, 6, 8, 76⟩,
  ⟨882, 98, 6, 8, 92⟩,
  ⟨882, 112, 6, 8, 92⟩,
  ⟨882, 114, 6, 10, 96⟩,
  ⟨882, 256, 8, 8, 48⟩,
  ⟨882, 258, 6, 8, 76⟩,
  ⟨882, 272, 6, 8, 76⟩,
  ⟨882, 274, 6, 8, 90⟩,
  ⟨882, 288, 6, 8, 76⟩,
  ⟨882, 290, 6, 8, 92⟩,
  ⟨882, 304, 6, 8, 92⟩,
  ⟨882, 306, 6, 10, 96⟩,
  ⟨882, 320, 6, 8, 76⟩,
  ⟨882, 322, 6, 8, 92⟩,
  ⟨882, 336, 6, 8, 92⟩,
  ⟨882, 338, 6, 10, 96⟩,
  ⟨882, 352, 4, 10, 92⟩,
  ⟨882, 354, 4, 10, 98⟩,
  ⟨882, 368, 4, 10, 98⟩,
  ⟨882, 370, 6, 10, 94⟩,
  ⟨882, 512, 8, 8, 48⟩,
  ⟨882, 514, 6, 8, 76⟩,
  ⟨882, 528, 6, 8, 76⟩,
  ⟨882, 530, 6, 8, 90⟩,
  ⟨882, 544, 6, 8, 76⟩,
  ⟨882, 546, 6, 8, 92⟩,
  ⟨882, 560, 6, 8, 92⟩,
  ⟨882, 562, 6, 10, 96⟩,
  ⟨882, 576, 6, 8, 76⟩,
  ⟨882, 578, 6, 8, 92⟩,
  ⟨882, 592, 6, 8, 92⟩,
  ⟨882, 594, 6, 10, 96⟩,
  ⟨882, 608, 4, 10, 92⟩,
  ⟨882, 610, 4, 10, 98⟩,
  ⟨882, 624, 4, 10, 98⟩,
  ⟨882, 626, 6, 10, 94⟩,
  ⟨882, 768, 6, 8, 76⟩,
  ⟨882, 770, 6, 8, 92⟩,
  ⟨882, 784, 6, 8, 92⟩,
  ⟨882, 786, 6, 10, 96⟩,
  ⟨882, 800, 4, 10, 92⟩,
  ⟨882, 802, 4, 10, 98⟩,
  ⟨882, 816, 4, 10, 98⟩,
  ⟨882, 818, 6, 10, 94⟩,
  ⟨882, 832, 4, 10, 92⟩,
  ⟨882, 834, 4, 10, 98⟩,
  ⟨882, 848, 4, 10, 98⟩,
  ⟨882, 850, 6, 10, 94⟩,
  ⟨882, 864, 2, 12, 86⟩,
  ⟨882, 866, 2, 12, 84⟩,
  ⟨882, 880, 2, 12, 84⟩,
  ⟨882, 882, 0, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange882Keys : erdos1011PriceS10A7L5EdgeRange882Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange882Domain 882 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange882Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange882Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange882 {R J : Nat}
    (hR : 882 ≤ R ∧ R < 883) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange882Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange882Keys erdos1011PriceS10A7L5EdgeRange882Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange882
