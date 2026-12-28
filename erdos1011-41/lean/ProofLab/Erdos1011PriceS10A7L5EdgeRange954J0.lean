import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange954J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 810))
def erdos1011PriceS10A7L5EdgeRange954J0Table : List Erdos1011PriceWitness := [
  ⟨954, 2, 6, 2, 48⟩,
  ⟨954, 8, 6, 4, 50⟩,
  ⟨954, 10, 6, 4, 80⟩,
  ⟨954, 16, 6, 4, 50⟩,
  ⟨954, 18, 6, 4, 80⟩,
  ⟨954, 32, 6, 6, 50⟩,
  ⟨954, 34, 6, 6, 80⟩,
  ⟨954, 40, 6, 6, 82⟩,
  ⟨954, 42, 6, 6, 102⟩,
  ⟨954, 48, 6, 6, 82⟩,
  ⟨954, 50, 6, 6, 102⟩,
  ⟨954, 128, 6, 6, 50⟩,
  ⟨954, 130, 6, 6, 80⟩,
  ⟨954, 136, 6, 6, 82⟩,
  ⟨954, 138, 6, 6, 102⟩,
  ⟨954, 144, 6, 6, 82⟩,
  ⟨954, 146, 6, 6, 102⟩,
  ⟨954, 160, 5, 8, 82⟩,
  ⟨954, 162, 4, 8, 100⟩,
  ⟨954, 168, 4, 8, 100⟩,
  ⟨954, 170, 4, 8, 110⟩,
  ⟨954, 176, 4, 8, 100⟩,
  ⟨954, 178, 4, 8, 110⟩,
  ⟨954, 256, 6, 6, 50⟩,
  ⟨954, 258, 6, 6, 80⟩,
  ⟨954, 264, 6, 6, 82⟩,
  ⟨954, 266, 6, 6, 102⟩,
  ⟨954, 272, 6, 6, 82⟩,
  ⟨954, 274, 6, 6, 102⟩,
  ⟨954, 288, 5, 8, 82⟩,
  ⟨954, 290, 4, 8, 100⟩,
  ⟨954, 296, 4, 8, 100⟩,
  ⟨954, 298, 4, 8, 110⟩,
  ⟨954, 304, 4, 8, 100⟩,
  ⟨954, 306, 4, 8, 110⟩,
  ⟨954, 384, 5, 8, 82⟩,
  ⟨954, 386, 4, 8, 100⟩,
  ⟨954, 392, 4, 8, 100⟩,
  ⟨954, 394, 4, 8, 110⟩,
  ⟨954, 400, 4, 8, 100⟩,
  ⟨954, 402, 4, 8, 110⟩,
  ⟨954, 416, 4, 10, 94⟩,
  ⟨954, 418, 4, 10, 104⟩,
  ⟨954, 424, 4, 10, 104⟩,
  ⟨954, 426, 4, 10, 108⟩,
  ⟨954, 432, 4, 10, 104⟩,
  ⟨954, 434, 4, 10, 108⟩,
  ⟨954, 512, 6, 6, 50⟩,
  ⟨954, 514, 6, 6, 80⟩,
  ⟨954, 520, 6, 6, 82⟩,
  ⟨954, 522, 6, 6, 102⟩,
  ⟨954, 528, 6, 6, 82⟩,
  ⟨954, 530, 6, 6, 102⟩,
  ⟨954, 544, 5, 8, 82⟩,
  ⟨954, 546, 4, 8, 100⟩,
  ⟨954, 552, 4, 8, 100⟩,
  ⟨954, 554, 4, 8, 110⟩,
  ⟨954, 560, 4, 8, 100⟩,
  ⟨954, 562, 4, 8, 110⟩,
  ⟨954, 640, 5, 8, 82⟩,
  ⟨954, 642, 4, 8, 100⟩,
  ⟨954, 648, 4, 8, 100⟩,
  ⟨954, 650, 4, 8, 110⟩,
  ⟨954, 656, 4, 8, 100⟩,
  ⟨954, 658, 4, 8, 110⟩,
  ⟨954, 672, 4, 10, 94⟩,
  ⟨954, 674, 4, 10, 104⟩,
  ⟨954, 680, 4, 10, 104⟩,
  ⟨954, 682, 4, 10, 108⟩,
  ⟨954, 688, 4, 10, 104⟩,
  ⟨954, 690, 4, 10, 108⟩,
  ⟨954, 768, 5, 8, 82⟩,
  ⟨954, 770, 4, 8, 100⟩,
  ⟨954, 776, 4, 8, 100⟩,
  ⟨954, 778, 4, 8, 110⟩,
  ⟨954, 784, 4, 8, 100⟩,
  ⟨954, 786, 4, 8, 110⟩,
  ⟨954, 800, 4, 10, 94⟩,
  ⟨954, 802, 4, 10, 104⟩,
  ⟨954, 808, 4, 10, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange954J0Keys : erdos1011PriceS10A7L5EdgeRange954J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange954J0Domain 954 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange954J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange954J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange954J0 {R J : Nat}
    (hR : 954 ≤ R ∧ R < 955) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 810)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange954J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange954J0Keys erdos1011PriceS10A7L5EdgeRange954J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange954J0
