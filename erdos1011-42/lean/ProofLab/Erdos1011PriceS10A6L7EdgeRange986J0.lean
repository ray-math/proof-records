import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange986J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 842))
def erdos1011PriceS10A6L7EdgeRange986J0Table : List Erdos1011PriceWitness := [
  ⟨986, 2, 6, 2, 46⟩,
  ⟨986, 8, 6, 4, 48⟩,
  ⟨986, 10, 6, 4, 78⟩,
  ⟨986, 16, 6, 4, 48⟩,
  ⟨986, 18, 6, 4, 76⟩,
  ⟨986, 64, 6, 2, 46⟩,
  ⟨986, 66, 6, 4, 74⟩,
  ⟨986, 72, 6, 4, 76⟩,
  ⟨986, 74, 6, 4, 96⟩,
  ⟨986, 80, 6, 4, 78⟩,
  ⟨986, 82, 6, 4, 96⟩,
  ⟨986, 128, 6, 6, 48⟩,
  ⟨986, 130, 5, 6, 78⟩,
  ⟨986, 136, 5, 6, 79⟩,
  ⟨986, 138, 4, 6, 96⟩,
  ⟨986, 144, 5, 6, 79⟩,
  ⟨986, 146, 4, 6, 94⟩,
  ⟨986, 192, 5, 6, 78⟩,
  ⟨986, 194, 4, 6, 94⟩,
  ⟨986, 200, 4, 6, 94⟩,
  ⟨986, 202, 4, 6, 104⟩,
  ⟨986, 208, 4, 6, 96⟩,
  ⟨986, 210, 4, 6, 104⟩,
  ⟨986, 256, 6, 6, 48⟩,
  ⟨986, 258, 5, 6, 78⟩,
  ⟨986, 264, 5, 6, 79⟩,
  ⟨986, 266, 4, 6, 96⟩,
  ⟨986, 272, 5, 6, 79⟩,
  ⟨986, 274, 4, 6, 94⟩,
  ⟨986, 320, 5, 6, 78⟩,
  ⟨986, 322, 4, 6, 94⟩,
  ⟨986, 328, 4, 6, 94⟩,
  ⟨986, 330, 4, 6, 104⟩,
  ⟨986, 336, 4, 6, 96⟩,
  ⟨986, 338, 4, 6, 104⟩,
  ⟨986, 384, 4, 8, 72⟩,
  ⟨986, 386, 4, 8, 88⟩,
  ⟨986, 392, 4, 8, 88⟩,
  ⟨986, 394, 4, 8, 98⟩,
  ⟨986, 400, 4, 8, 88⟩,
  ⟨986, 402, 4, 8, 96⟩,
  ⟨986, 448, 4, 8, 88⟩,
  ⟨986, 450, 4, 8, 96⟩,
  ⟨986, 456, 4, 8, 96⟩,
  ⟨986, 458, 4, 8, 100⟩,
  ⟨986, 464, 4, 8, 98⟩,
  ⟨986, 466, 4, 8, 100⟩,
  ⟨986, 512, 6, 6, 48⟩,
  ⟨986, 514, 5, 6, 78⟩,
  ⟨986, 520, 5, 6, 79⟩,
  ⟨986, 522, 4, 6, 96⟩,
  ⟨986, 528, 5, 6, 79⟩,
  ⟨986, 530, 4, 6, 94⟩,
  ⟨986, 576, 5, 6, 78⟩,
  ⟨986, 578, 4, 6, 94⟩,
  ⟨986, 584, 4, 6, 94⟩,
  ⟨986, 586, 4, 6, 104⟩,
  ⟨986, 592, 4, 6, 96⟩,
  ⟨986, 594, 4, 6, 104⟩,
  ⟨986, 640, 4, 8, 72⟩,
  ⟨986, 642, 4, 8, 88⟩,
  ⟨986, 648, 4, 8, 88⟩,
  ⟨986, 650, 4, 8, 98⟩,
  ⟨986, 656, 4, 8, 88⟩,
  ⟨986, 658, 4, 8, 96⟩,
  ⟨986, 704, 4, 8, 88⟩,
  ⟨986, 706, 4, 8, 96⟩,
  ⟨986, 712, 4, 8, 96⟩,
  ⟨986, 714, 4, 8, 100⟩,
  ⟨986, 720, 4, 8, 98⟩,
  ⟨986, 722, 4, 8, 100⟩,
  ⟨986, 768, 4, 8, 72⟩,
  ⟨986, 770, 4, 8, 88⟩,
  ⟨986, 776, 4, 8, 88⟩,
  ⟨986, 778, 4, 8, 98⟩,
  ⟨986, 784, 4, 8, 88⟩,
  ⟨986, 786, 4, 8, 96⟩,
  ⟨986, 832, 4, 8, 88⟩,
  ⟨986, 834, 4, 8, 96⟩,
  ⟨986, 840, 4, 8, 96⟩]

theorem erdos1011PriceS10A6L7EdgeRange986J0Keys : erdos1011PriceS10A6L7EdgeRange986J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange986J0Domain 986 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange986J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange986J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange986J0 {R J : Nat}
    (hR : 986 ≤ R ∧ R < 987) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 842)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange986J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange986J0Keys erdos1011PriceS10A6L7EdgeRange986J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange986J0
