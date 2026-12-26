import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange986J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 842))
def erdos1011PriceS10A6L5StarRange986J0Table : List Erdos1011PriceWitness := [
  ⟨986, 2, 6, 2, 48⟩,
  ⟨986, 8, 6, 4, 50⟩,
  ⟨986, 10, 6, 4, 80⟩,
  ⟨986, 16, 6, 4, 50⟩,
  ⟨986, 18, 6, 4, 80⟩,
  ⟨986, 64, 6, 6, 50⟩,
  ⟨986, 66, 6, 6, 80⟩,
  ⟨986, 72, 6, 6, 82⟩,
  ⟨986, 74, 6, 6, 102⟩,
  ⟨986, 80, 6, 6, 82⟩,
  ⟨986, 82, 6, 6, 102⟩,
  ⟨986, 128, 6, 6, 50⟩,
  ⟨986, 130, 6, 6, 80⟩,
  ⟨986, 136, 6, 6, 82⟩,
  ⟨986, 138, 6, 6, 102⟩,
  ⟨986, 144, 6, 6, 82⟩,
  ⟨986, 146, 6, 6, 102⟩,
  ⟨986, 192, 5, 8, 82⟩,
  ⟨986, 194, 4, 8, 100⟩,
  ⟨986, 200, 4, 8, 100⟩,
  ⟨986, 202, 4, 8, 110⟩,
  ⟨986, 208, 4, 8, 100⟩,
  ⟨986, 210, 4, 8, 110⟩,
  ⟨986, 256, 6, 6, 50⟩,
  ⟨986, 258, 6, 6, 80⟩,
  ⟨986, 264, 6, 6, 82⟩,
  ⟨986, 266, 6, 6, 102⟩,
  ⟨986, 272, 6, 6, 82⟩,
  ⟨986, 274, 6, 6, 102⟩,
  ⟨986, 320, 5, 8, 82⟩,
  ⟨986, 322, 4, 8, 100⟩,
  ⟨986, 328, 4, 8, 100⟩,
  ⟨986, 330, 4, 8, 110⟩,
  ⟨986, 336, 4, 8, 100⟩,
  ⟨986, 338, 4, 8, 110⟩,
  ⟨986, 384, 5, 8, 82⟩,
  ⟨986, 386, 4, 8, 100⟩,
  ⟨986, 392, 4, 8, 100⟩,
  ⟨986, 394, 4, 8, 110⟩,
  ⟨986, 400, 4, 8, 100⟩,
  ⟨986, 402, 4, 8, 110⟩,
  ⟨986, 448, 4, 10, 94⟩,
  ⟨986, 450, 4, 10, 104⟩,
  ⟨986, 456, 4, 10, 104⟩,
  ⟨986, 458, 4, 10, 108⟩,
  ⟨986, 464, 4, 10, 104⟩,
  ⟨986, 466, 4, 10, 108⟩,
  ⟨986, 512, 6, 6, 50⟩,
  ⟨986, 514, 6, 6, 80⟩,
  ⟨986, 520, 6, 6, 82⟩,
  ⟨986, 522, 6, 6, 102⟩,
  ⟨986, 528, 6, 6, 82⟩,
  ⟨986, 530, 6, 6, 102⟩,
  ⟨986, 576, 5, 8, 82⟩,
  ⟨986, 578, 4, 8, 100⟩,
  ⟨986, 584, 4, 8, 100⟩,
  ⟨986, 586, 4, 8, 110⟩,
  ⟨986, 592, 4, 8, 100⟩,
  ⟨986, 594, 4, 8, 110⟩,
  ⟨986, 640, 5, 8, 82⟩,
  ⟨986, 642, 4, 8, 100⟩,
  ⟨986, 648, 4, 8, 100⟩,
  ⟨986, 650, 4, 8, 110⟩,
  ⟨986, 656, 4, 8, 100⟩,
  ⟨986, 658, 4, 8, 110⟩,
  ⟨986, 704, 4, 10, 94⟩,
  ⟨986, 706, 4, 10, 104⟩,
  ⟨986, 712, 4, 10, 104⟩,
  ⟨986, 714, 4, 10, 108⟩,
  ⟨986, 720, 4, 10, 104⟩,
  ⟨986, 722, 4, 10, 108⟩,
  ⟨986, 768, 5, 8, 82⟩,
  ⟨986, 770, 4, 8, 100⟩,
  ⟨986, 776, 4, 8, 100⟩,
  ⟨986, 778, 4, 8, 110⟩,
  ⟨986, 784, 4, 8, 100⟩,
  ⟨986, 786, 4, 8, 110⟩,
  ⟨986, 832, 4, 10, 94⟩,
  ⟨986, 834, 4, 10, 104⟩,
  ⟨986, 840, 4, 10, 104⟩]

theorem erdos1011PriceS10A6L5StarRange986J0Keys : erdos1011PriceS10A6L5StarRange986J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange986J0Domain 986 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange986J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange986J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange986J0 {R J : Nat}
    (hR : 986 ≤ R ∧ R < 987) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 842)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange986J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange986J0Keys erdos1011PriceS10A6L5StarRange986J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange986J0
