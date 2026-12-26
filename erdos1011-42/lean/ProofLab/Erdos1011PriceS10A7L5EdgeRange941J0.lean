import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange941J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 805))
def erdos1011PriceS10A7L5EdgeRange941J0Table : List Erdos1011PriceWitness := [
  ⟨941, 1, 6, 2, 48⟩,
  ⟨941, 4, 6, 4, 50⟩,
  ⟨941, 5, 6, 4, 80⟩,
  ⟨941, 8, 6, 4, 50⟩,
  ⟨941, 9, 6, 4, 80⟩,
  ⟨941, 32, 6, 6, 50⟩,
  ⟨941, 33, 6, 6, 80⟩,
  ⟨941, 36, 6, 6, 82⟩,
  ⟨941, 37, 6, 6, 102⟩,
  ⟨941, 40, 6, 6, 82⟩,
  ⟨941, 41, 6, 6, 102⟩,
  ⟨941, 128, 6, 6, 50⟩,
  ⟨941, 129, 6, 6, 80⟩,
  ⟨941, 132, 6, 6, 82⟩,
  ⟨941, 133, 6, 6, 102⟩,
  ⟨941, 136, 6, 6, 82⟩,
  ⟨941, 137, 6, 6, 102⟩,
  ⟨941, 160, 5, 8, 82⟩,
  ⟨941, 161, 4, 8, 100⟩,
  ⟨941, 164, 4, 8, 100⟩,
  ⟨941, 165, 4, 8, 110⟩,
  ⟨941, 168, 4, 8, 100⟩,
  ⟨941, 169, 4, 8, 110⟩,
  ⟨941, 256, 6, 6, 50⟩,
  ⟨941, 257, 6, 6, 80⟩,
  ⟨941, 260, 6, 6, 82⟩,
  ⟨941, 261, 6, 6, 102⟩,
  ⟨941, 264, 6, 6, 82⟩,
  ⟨941, 265, 6, 6, 102⟩,
  ⟨941, 288, 5, 8, 82⟩,
  ⟨941, 289, 4, 8, 100⟩,
  ⟨941, 292, 4, 8, 100⟩,
  ⟨941, 293, 4, 8, 110⟩,
  ⟨941, 296, 4, 8, 100⟩,
  ⟨941, 297, 4, 8, 110⟩,
  ⟨941, 384, 5, 8, 82⟩,
  ⟨941, 385, 4, 8, 100⟩,
  ⟨941, 388, 4, 8, 100⟩,
  ⟨941, 389, 4, 8, 110⟩,
  ⟨941, 392, 4, 8, 100⟩,
  ⟨941, 393, 4, 8, 110⟩,
  ⟨941, 416, 4, 10, 94⟩,
  ⟨941, 417, 4, 10, 104⟩,
  ⟨941, 420, 4, 10, 104⟩,
  ⟨941, 421, 4, 10, 108⟩,
  ⟨941, 424, 4, 10, 104⟩,
  ⟨941, 425, 4, 10, 108⟩,
  ⟨941, 512, 6, 6, 50⟩,
  ⟨941, 513, 6, 6, 80⟩,
  ⟨941, 516, 6, 6, 82⟩,
  ⟨941, 517, 6, 6, 102⟩,
  ⟨941, 520, 6, 6, 82⟩,
  ⟨941, 521, 6, 6, 102⟩,
  ⟨941, 544, 5, 8, 82⟩,
  ⟨941, 545, 4, 8, 100⟩,
  ⟨941, 548, 4, 8, 100⟩,
  ⟨941, 549, 4, 8, 110⟩,
  ⟨941, 552, 4, 8, 100⟩,
  ⟨941, 553, 4, 8, 110⟩,
  ⟨941, 640, 5, 8, 82⟩,
  ⟨941, 641, 4, 8, 100⟩,
  ⟨941, 644, 4, 8, 100⟩,
  ⟨941, 645, 4, 8, 110⟩,
  ⟨941, 648, 4, 8, 100⟩,
  ⟨941, 649, 4, 8, 110⟩,
  ⟨941, 672, 4, 10, 94⟩,
  ⟨941, 673, 4, 10, 104⟩,
  ⟨941, 676, 4, 10, 104⟩,
  ⟨941, 677, 4, 10, 108⟩,
  ⟨941, 680, 4, 10, 104⟩,
  ⟨941, 681, 4, 10, 108⟩,
  ⟨941, 768, 5, 8, 82⟩,
  ⟨941, 769, 4, 8, 100⟩,
  ⟨941, 772, 4, 8, 100⟩,
  ⟨941, 773, 4, 8, 110⟩,
  ⟨941, 776, 4, 8, 100⟩,
  ⟨941, 777, 4, 8, 110⟩,
  ⟨941, 800, 4, 10, 94⟩,
  ⟨941, 801, 4, 10, 104⟩,
  ⟨941, 804, 4, 10, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange941J0Keys : erdos1011PriceS10A7L5EdgeRange941J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange941J0Domain 941 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange941J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange941J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange941J0 {R J : Nat}
    (hR : 941 ≤ R ∧ R < 942) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 805)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange941J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange941J0Keys erdos1011PriceS10A7L5EdgeRange941J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange941J0
