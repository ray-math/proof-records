import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange885J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 805))
def erdos1011PriceS10A6L5StarRange885J0Table : List Erdos1011PriceWitness := [
  ⟨885, 1, 6, 4, 50⟩,
  ⟨885, 4, 6, 2, 48⟩,
  ⟨885, 5, 6, 4, 80⟩,
  ⟨885, 16, 6, 4, 50⟩,
  ⟨885, 20, 6, 4, 80⟩,
  ⟨885, 32, 6, 6, 50⟩,
  ⟨885, 33, 6, 6, 82⟩,
  ⟨885, 36, 6, 6, 80⟩,
  ⟨885, 37, 6, 6, 102⟩,
  ⟨885, 48, 6, 6, 82⟩,
  ⟨885, 52, 6, 6, 102⟩,
  ⟨885, 64, 6, 6, 50⟩,
  ⟨885, 65, 6, 6, 82⟩,
  ⟨885, 68, 6, 6, 80⟩,
  ⟨885, 69, 6, 6, 102⟩,
  ⟨885, 80, 6, 6, 82⟩,
  ⟨885, 84, 6, 6, 102⟩,
  ⟨885, 96, 5, 8, 82⟩,
  ⟨885, 97, 4, 8, 100⟩,
  ⟨885, 100, 4, 8, 100⟩,
  ⟨885, 101, 4, 8, 110⟩,
  ⟨885, 112, 4, 8, 100⟩,
  ⟨885, 116, 4, 8, 110⟩,
  ⟨885, 256, 6, 6, 50⟩,
  ⟨885, 257, 6, 6, 82⟩,
  ⟨885, 260, 6, 6, 80⟩,
  ⟨885, 261, 6, 6, 102⟩,
  ⟨885, 272, 6, 6, 82⟩,
  ⟨885, 276, 6, 6, 102⟩,
  ⟨885, 288, 5, 8, 82⟩,
  ⟨885, 289, 4, 8, 100⟩,
  ⟨885, 292, 4, 8, 100⟩,
  ⟨885, 293, 4, 8, 110⟩,
  ⟨885, 304, 4, 8, 100⟩,
  ⟨885, 308, 4, 8, 110⟩,
  ⟨885, 320, 5, 8, 82⟩,
  ⟨885, 321, 4, 8, 100⟩,
  ⟨885, 324, 4, 8, 100⟩,
  ⟨885, 325, 4, 8, 110⟩,
  ⟨885, 336, 4, 8, 100⟩,
  ⟨885, 340, 4, 8, 110⟩,
  ⟨885, 352, 4, 10, 94⟩,
  ⟨885, 353, 4, 10, 104⟩,
  ⟨885, 356, 4, 10, 104⟩,
  ⟨885, 357, 4, 10, 108⟩,
  ⟨885, 368, 4, 10, 104⟩,
  ⟨885, 372, 4, 10, 108⟩,
  ⟨885, 512, 6, 6, 50⟩,
  ⟨885, 513, 6, 6, 82⟩,
  ⟨885, 516, 6, 6, 80⟩,
  ⟨885, 517, 6, 6, 102⟩,
  ⟨885, 528, 6, 6, 82⟩,
  ⟨885, 532, 6, 6, 102⟩,
  ⟨885, 544, 5, 8, 82⟩,
  ⟨885, 545, 4, 8, 100⟩,
  ⟨885, 548, 4, 8, 100⟩,
  ⟨885, 549, 4, 8, 110⟩,
  ⟨885, 560, 4, 8, 100⟩,
  ⟨885, 564, 4, 8, 110⟩,
  ⟨885, 576, 5, 8, 82⟩,
  ⟨885, 577, 4, 8, 100⟩,
  ⟨885, 580, 4, 8, 100⟩,
  ⟨885, 581, 4, 8, 110⟩,
  ⟨885, 592, 4, 8, 100⟩,
  ⟨885, 596, 4, 8, 110⟩,
  ⟨885, 608, 4, 10, 94⟩,
  ⟨885, 609, 4, 10, 104⟩,
  ⟨885, 612, 4, 10, 104⟩,
  ⟨885, 613, 4, 10, 108⟩,
  ⟨885, 624, 4, 10, 104⟩,
  ⟨885, 628, 4, 10, 108⟩,
  ⟨885, 768, 5, 8, 82⟩,
  ⟨885, 769, 4, 8, 100⟩,
  ⟨885, 772, 4, 8, 100⟩,
  ⟨885, 773, 4, 8, 110⟩,
  ⟨885, 784, 4, 8, 100⟩,
  ⟨885, 788, 4, 8, 110⟩,
  ⟨885, 800, 4, 10, 94⟩,
  ⟨885, 801, 4, 10, 104⟩,
  ⟨885, 804, 4, 10, 104⟩]

theorem erdos1011PriceS10A6L5StarRange885J0Keys : erdos1011PriceS10A6L5StarRange885J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange885J0Domain 885 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange885J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange885J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange885J0 {R J : Nat}
    (hR : 885 ≤ R ∧ R < 886) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 805)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange885J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange885J0Keys erdos1011PriceS10A6L5StarRange885J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange885J0
