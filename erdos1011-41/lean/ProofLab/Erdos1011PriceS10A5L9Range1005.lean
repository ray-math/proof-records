import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1005Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range1005Table : List Erdos1011PriceWitness := [
  ⟨1005, 1, 4, 2, 40⟩,
  ⟨1005, 4, 4, 2, 40⟩,
  ⟨1005, 5, 4, 4, 66⟩,
  ⟨1005, 8, 4, 2, 40⟩,
  ⟨1005, 9, 4, 4, 64⟩,
  ⟨1005, 32, 4, 2, 40⟩,
  ⟨1005, 33, 4, 4, 64⟩,
  ⟨1005, 36, 4, 4, 64⟩,
  ⟨1005, 37, 4, 4, 84⟩,
  ⟨1005, 40, 4, 4, 66⟩,
  ⟨1005, 41, 4, 4, 84⟩,
  ⟨1005, 64, 4, 4, 40⟩,
  ⟨1005, 65, 4, 4, 66⟩,
  ⟨1005, 68, 4, 4, 66⟩,
  ⟨1005, 69, 4, 6, 86⟩,
  ⟨1005, 72, 4, 4, 66⟩,
  ⟨1005, 73, 3, 6, 84⟩,
  ⟨1005, 128, 4, 4, 40⟩,
  ⟨1005, 129, 4, 4, 66⟩,
  ⟨1005, 132, 4, 4, 66⟩,
  ⟨1005, 133, 4, 6, 86⟩,
  ⟨1005, 136, 4, 4, 66⟩,
  ⟨1005, 137, 4, 6, 84⟩,
  ⟨1005, 160, 4, 4, 66⟩,
  ⟨1005, 161, 4, 6, 84⟩,
  ⟨1005, 164, 4, 6, 84⟩,
  ⟨1005, 165, 4, 6, 98⟩,
  ⟨1005, 168, 4, 6, 86⟩,
  ⟨1005, 169, 4, 6, 98⟩,
  ⟨1005, 256, 4, 4, 40⟩,
  ⟨1005, 260, 4, 4, 66⟩,
  ⟨1005, 264, 4, 4, 66⟩,
  ⟨1005, 288, 4, 4, 66⟩,
  ⟨1005, 292, 3, 6, 84⟩,
  ⟨1005, 296, 4, 6, 86⟩,
  ⟨1005, 320, 4, 6, 66⟩,
  ⟨1005, 324, 3, 7, 83⟩,
  ⟨1005, 328, 3, 7, 83⟩,
  ⟨1005, 512, 4, 4, 40⟩,
  ⟨1005, 513, 4, 4, 66⟩,
  ⟨1005, 516, 4, 4, 66⟩,
  ⟨1005, 517, 3, 6, 86⟩,
  ⟨1005, 520, 4, 4, 66⟩,
  ⟨1005, 521, 3, 6, 82⟩,
  ⟨1005, 544, 4, 4, 66⟩,
  ⟨1005, 545, 3, 6, 82⟩,
  ⟨1005, 548, 3, 6, 82⟩,
  ⟨1005, 549, 3, 7, 96⟩,
  ⟨1005, 552, 3, 6, 86⟩,
  ⟨1005, 553, 3, 7, 96⟩,
  ⟨1005, 576, 3, 6, 65⟩,
  ⟨1005, 577, 3, 7, 81⟩,
  ⟨1005, 580, 3, 7, 81⟩,
  ⟨1005, 581, 3, 8, 94⟩,
  ⟨1005, 584, 3, 7, 81⟩,
  ⟨1005, 585, 2, 8, 92⟩,
  ⟨1005, 640, 3, 6, 66⟩,
  ⟨1005, 641, 3, 6, 83⟩,
  ⟨1005, 644, 3, 6, 83⟩,
  ⟨1005, 645, 3, 8, 96⟩,
  ⟨1005, 648, 3, 6, 83⟩,
  ⟨1005, 649, 3, 7, 94⟩,
  ⟨1005, 672, 3, 6, 83⟩,
  ⟨1005, 673, 3, 7, 94⟩,
  ⟨1005, 676, 3, 7, 94⟩,
  ⟨1005, 677, 3, 8, 102⟩,
  ⟨1005, 680, 3, 8, 96⟩,
  ⟨1005, 681, 3, 8, 102⟩,
  ⟨1005, 768, 3, 6, 65⟩,
  ⟨1005, 772, 3, 7, 81⟩,
  ⟨1005, 776, 3, 7, 81⟩,
  ⟨1005, 800, 3, 7, 81⟩,
  ⟨1005, 804, 2, 8, 92⟩,
  ⟨1005, 808, 3, 8, 94⟩,
  ⟨1005, 832, 3, 8, 80⟩,
  ⟨1005, 836, 2, 8, 92⟩,
  ⟨1005, 840, 2, 8, 92⟩]

theorem erdos1011PriceS10A5L9Range1005Keys : erdos1011PriceS10A5L9Range1005Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1005Domain 1005 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1005Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1005Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1005 {R J : Nat}
    (hR : 1005 ≤ R ∧ R < 1006) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1005Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1005Keys erdos1011PriceS10A5L9Range1005Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1005
