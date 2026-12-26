import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange982J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 848))
def erdos1011PriceS10A6L7EdgeRange982J0Table : List Erdos1011PriceWitness := [
  ⟨982, 2, 6, 4, 48⟩,
  ⟨982, 4, 6, 4, 48⟩,
  ⟨982, 16, 6, 2, 46⟩,
  ⟨982, 18, 6, 4, 76⟩,
  ⟨982, 20, 6, 4, 78⟩,
  ⟨982, 64, 6, 2, 46⟩,
  ⟨982, 66, 6, 4, 78⟩,
  ⟨982, 68, 6, 4, 76⟩,
  ⟨982, 80, 6, 4, 74⟩,
  ⟨982, 82, 6, 4, 96⟩,
  ⟨982, 84, 6, 4, 96⟩,
  ⟨982, 128, 6, 6, 48⟩,
  ⟨982, 130, 5, 6, 79⟩,
  ⟨982, 132, 5, 6, 79⟩,
  ⟨982, 144, 5, 6, 78⟩,
  ⟨982, 146, 4, 6, 94⟩,
  ⟨982, 148, 4, 6, 96⟩,
  ⟨982, 192, 5, 6, 78⟩,
  ⟨982, 194, 4, 6, 96⟩,
  ⟨982, 196, 4, 6, 94⟩,
  ⟨982, 208, 4, 6, 94⟩,
  ⟨982, 210, 4, 6, 104⟩,
  ⟨982, 212, 4, 6, 104⟩,
  ⟨982, 256, 6, 6, 48⟩,
  ⟨982, 258, 5, 6, 79⟩,
  ⟨982, 260, 5, 6, 79⟩,
  ⟨982, 272, 5, 6, 78⟩,
  ⟨982, 274, 4, 6, 94⟩,
  ⟨982, 276, 4, 6, 96⟩,
  ⟨982, 320, 5, 6, 78⟩,
  ⟨982, 322, 4, 6, 96⟩,
  ⟨982, 324, 4, 6, 94⟩,
  ⟨982, 336, 4, 6, 94⟩,
  ⟨982, 338, 4, 6, 104⟩,
  ⟨982, 340, 4, 6, 104⟩,
  ⟨982, 384, 4, 8, 72⟩,
  ⟨982, 386, 4, 8, 88⟩,
  ⟨982, 388, 4, 8, 88⟩,
  ⟨982, 400, 4, 8, 88⟩,
  ⟨982, 402, 4, 8, 96⟩,
  ⟨982, 404, 4, 8, 98⟩,
  ⟨982, 448, 4, 8, 88⟩,
  ⟨982, 450, 4, 8, 98⟩,
  ⟨982, 452, 4, 8, 96⟩,
  ⟨982, 464, 4, 8, 96⟩,
  ⟨982, 466, 4, 8, 100⟩,
  ⟨982, 468, 4, 8, 100⟩,
  ⟨982, 512, 6, 6, 48⟩,
  ⟨982, 514, 5, 6, 79⟩,
  ⟨982, 516, 5, 6, 79⟩,
  ⟨982, 528, 5, 6, 78⟩,
  ⟨982, 530, 4, 6, 94⟩,
  ⟨982, 532, 4, 6, 96⟩,
  ⟨982, 576, 5, 6, 78⟩,
  ⟨982, 578, 4, 6, 96⟩,
  ⟨982, 580, 4, 6, 94⟩,
  ⟨982, 592, 4, 6, 94⟩,
  ⟨982, 594, 4, 6, 104⟩,
  ⟨982, 596, 4, 6, 104⟩,
  ⟨982, 640, 4, 8, 72⟩,
  ⟨982, 642, 4, 8, 88⟩,
  ⟨982, 644, 4, 8, 88⟩,
  ⟨982, 656, 4, 8, 88⟩,
  ⟨982, 658, 4, 8, 96⟩,
  ⟨982, 660, 4, 8, 98⟩,
  ⟨982, 704, 4, 8, 88⟩,
  ⟨982, 706, 4, 8, 98⟩,
  ⟨982, 708, 4, 8, 96⟩,
  ⟨982, 720, 4, 8, 96⟩,
  ⟨982, 722, 4, 8, 100⟩,
  ⟨982, 724, 4, 8, 100⟩,
  ⟨982, 768, 4, 8, 72⟩,
  ⟨982, 770, 4, 8, 88⟩,
  ⟨982, 772, 4, 8, 88⟩,
  ⟨982, 784, 4, 8, 88⟩,
  ⟨982, 786, 4, 8, 96⟩,
  ⟨982, 788, 4, 8, 98⟩,
  ⟨982, 832, 4, 8, 88⟩,
  ⟨982, 834, 4, 8, 98⟩,
  ⟨982, 836, 4, 8, 96⟩]

theorem erdos1011PriceS10A6L7EdgeRange982J0Keys : erdos1011PriceS10A6L7EdgeRange982J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange982J0Domain 982 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange982J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange982J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange982J0 {R J : Nat}
    (hR : 982 ≤ R ∧ R < 983) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 848)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange982J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange982J0Keys erdos1011PriceS10A6L7EdgeRange982J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange982J0
