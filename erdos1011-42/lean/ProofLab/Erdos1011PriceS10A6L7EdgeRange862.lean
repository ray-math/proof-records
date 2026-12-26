import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange862Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange862Table : List Erdos1011PriceWitness := [
  ⟨862, 2, 6, 4, 50⟩,
  ⟨862, 4, 6, 6, 50⟩,
  ⟨862, 8, 6, 6, 50⟩,
  ⟨862, 10, 6, 6, 82⟩,
  ⟨862, 16, 6, 4, 50⟩,
  ⟨862, 18, 6, 6, 80⟩,
  ⟨862, 20, 6, 6, 82⟩,
  ⟨862, 64, 6, 2, 48⟩,
  ⟨862, 66, 6, 4, 80⟩,
  ⟨862, 68, 6, 6, 80⟩,
  ⟨862, 72, 6, 6, 80⟩,
  ⟨862, 74, 6, 6, 102⟩,
  ⟨862, 80, 6, 4, 80⟩,
  ⟨862, 82, 6, 6, 100⟩,
  ⟨862, 84, 6, 6, 102⟩,
  ⟨862, 256, 6, 6, 50⟩,
  ⟨862, 258, 6, 6, 82⟩,
  ⟨862, 260, 5, 8, 82⟩,
  ⟨862, 264, 5, 8, 82⟩,
  ⟨862, 266, 4, 8, 100⟩,
  ⟨862, 272, 6, 6, 82⟩,
  ⟨862, 274, 5, 8, 102⟩,
  ⟨862, 276, 4, 8, 100⟩,
  ⟨862, 320, 6, 6, 80⟩,
  ⟨862, 322, 6, 6, 102⟩,
  ⟨862, 324, 4, 8, 100⟩,
  ⟨862, 328, 4, 8, 100⟩,
  ⟨862, 330, 4, 8, 110⟩,
  ⟨862, 336, 6, 6, 102⟩,
  ⟨862, 338, 5, 8, 112⟩,
  ⟨862, 340, 4, 8, 110⟩,
  ⟨862, 512, 6, 6, 50⟩,
  ⟨862, 514, 6, 6, 82⟩,
  ⟨862, 516, 5, 8, 82⟩,
  ⟨862, 520, 5, 8, 82⟩,
  ⟨862, 522, 4, 8, 100⟩,
  ⟨862, 528, 6, 6, 82⟩,
  ⟨862, 530, 5, 8, 102⟩,
  ⟨862, 532, 4, 8, 100⟩,
  ⟨862, 576, 6, 6, 80⟩,
  ⟨862, 578, 6, 6, 102⟩,
  ⟨862, 580, 4, 8, 100⟩,
  ⟨862, 584, 4, 8, 100⟩,
  ⟨862, 586, 4, 8, 110⟩,
  ⟨862, 592, 6, 6, 102⟩,
  ⟨862, 594, 5, 8, 112⟩,
  ⟨862, 596, 4, 8, 110⟩,
  ⟨862, 768, 4, 8, 82⟩,
  ⟨862, 770, 4, 8, 98⟩,
  ⟨862, 772, 4, 10, 94⟩,
  ⟨862, 776, 4, 10, 94⟩,
  ⟨862, 778, 4, 10, 104⟩,
  ⟨862, 784, 4, 8, 98⟩,
  ⟨862, 786, 4, 8, 108⟩,
  ⟨862, 788, 4, 10, 104⟩,
  ⟨862, 832, 4, 8, 98⟩,
  ⟨862, 834, 4, 8, 108⟩,
  ⟨862, 836, 4, 10, 104⟩,
  ⟨862, 840, 4, 10, 104⟩,
  ⟨862, 842, 4, 10, 108⟩,
  ⟨862, 848, 4, 8, 108⟩,
  ⟨862, 850, 4, 10, 112⟩,
  ⟨862, 852, 4, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange862Keys : erdos1011PriceS10A6L7EdgeRange862Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange862Domain 862 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange862Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange862Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange862 {R J : Nat}
    (hR : 862 ≤ R ∧ R < 863) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange862Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange862Keys erdos1011PriceS10A6L7EdgeRange862Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange862
