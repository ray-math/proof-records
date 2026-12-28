import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange927J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 901))
def erdos1011PriceS10A7L5EdgeRange927J0Table : List Erdos1011PriceWitness := [
  ⟨927, 1, 4, 4, 48⟩,
  ⟨927, 2, 4, 4, 48⟩,
  ⟨927, 4, 4, 4, 48⟩,
  ⟨927, 5, 4, 6, 74⟩,
  ⟨927, 8, 4, 4, 48⟩,
  ⟨927, 9, 4, 6, 74⟩,
  ⟨927, 10, 4, 6, 74⟩,
  ⟨927, 16, 4, 4, 48⟩,
  ⟨927, 18, 4, 6, 74⟩,
  ⟨927, 20, 4, 6, 74⟩,
  ⟨927, 128, 4, 4, 48⟩,
  ⟨927, 129, 4, 6, 74⟩,
  ⟨927, 130, 4, 6, 74⟩,
  ⟨927, 132, 4, 6, 74⟩,
  ⟨927, 133, 4, 8, 96⟩,
  ⟨927, 136, 4, 6, 74⟩,
  ⟨927, 137, 4, 8, 96⟩,
  ⟨927, 138, 4, 8, 96⟩,
  ⟨927, 144, 4, 6, 74⟩,
  ⟨927, 146, 4, 8, 96⟩,
  ⟨927, 148, 4, 8, 96⟩,
  ⟨927, 256, 4, 4, 48⟩,
  ⟨927, 257, 4, 6, 74⟩,
  ⟨927, 258, 4, 6, 74⟩,
  ⟨927, 260, 4, 6, 74⟩,
  ⟨927, 261, 4, 8, 96⟩,
  ⟨927, 264, 4, 6, 74⟩,
  ⟨927, 265, 4, 8, 96⟩,
  ⟨927, 266, 4, 8, 96⟩,
  ⟨927, 272, 4, 6, 74⟩,
  ⟨927, 274, 4, 8, 96⟩,
  ⟨927, 276, 4, 8, 96⟩,
  ⟨927, 384, 4, 6, 74⟩,
  ⟨927, 385, 4, 8, 96⟩,
  ⟨927, 386, 4, 8, 96⟩,
  ⟨927, 388, 4, 8, 96⟩,
  ⟨927, 389, 4, 10, 114⟩,
  ⟨927, 392, 4, 8, 96⟩,
  ⟨927, 393, 4, 10, 114⟩,
  ⟨927, 394, 4, 10, 114⟩,
  ⟨927, 400, 4, 8, 96⟩,
  ⟨927, 402, 4, 10, 114⟩,
  ⟨927, 404, 4, 10, 114⟩,
  ⟨927, 512, 4, 4, 48⟩,
  ⟨927, 513, 4, 6, 74⟩,
  ⟨927, 514, 4, 6, 74⟩,
  ⟨927, 516, 4, 6, 74⟩,
  ⟨927, 517, 4, 8, 96⟩,
  ⟨927, 520, 4, 6, 74⟩,
  ⟨927, 521, 4, 8, 96⟩,
  ⟨927, 522, 4, 8, 96⟩,
  ⟨927, 528, 4, 6, 74⟩,
  ⟨927, 530, 4, 8, 96⟩,
  ⟨927, 532, 4, 8, 96⟩,
  ⟨927, 640, 4, 6, 74⟩,
  ⟨927, 641, 4, 8, 96⟩,
  ⟨927, 642, 4, 8, 96⟩,
  ⟨927, 644, 4, 8, 96⟩,
  ⟨927, 645, 4, 10, 114⟩,
  ⟨927, 648, 4, 8, 96⟩,
  ⟨927, 649, 4, 10, 114⟩,
  ⟨927, 650, 4, 10, 114⟩,
  ⟨927, 656, 4, 8, 96⟩,
  ⟨927, 658, 4, 10, 114⟩,
  ⟨927, 660, 4, 10, 114⟩,
  ⟨927, 768, 4, 6, 74⟩,
  ⟨927, 769, 4, 8, 96⟩,
  ⟨927, 770, 4, 8, 96⟩,
  ⟨927, 772, 4, 8, 96⟩,
  ⟨927, 773, 4, 10, 114⟩,
  ⟨927, 776, 4, 8, 96⟩,
  ⟨927, 777, 4, 10, 114⟩,
  ⟨927, 778, 4, 10, 114⟩,
  ⟨927, 784, 4, 8, 96⟩,
  ⟨927, 786, 4, 10, 114⟩,
  ⟨927, 788, 4, 10, 114⟩,
  ⟨927, 896, 4, 8, 96⟩,
  ⟨927, 897, 4, 10, 114⟩,
  ⟨927, 898, 4, 10, 114⟩,
  ⟨927, 900, 4, 10, 114⟩]

theorem erdos1011PriceS10A7L5EdgeRange927J0Keys : erdos1011PriceS10A7L5EdgeRange927J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange927J0Domain 927 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange927J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange927J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange927J0 {R J : Nat}
    (hR : 927 ≤ R ∧ R < 928) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 901)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange927J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange927J0Keys erdos1011PriceS10A7L5EdgeRange927J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange927J0
