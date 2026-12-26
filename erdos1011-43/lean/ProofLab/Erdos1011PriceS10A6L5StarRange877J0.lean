import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange877J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 805))
def erdos1011PriceS10A6L5StarRange877J0Table : List Erdos1011PriceWitness := [
  ⟨877, 1, 6, 2, 48⟩,
  ⟨877, 4, 6, 4, 50⟩,
  ⟨877, 5, 6, 4, 80⟩,
  ⟨877, 8, 6, 4, 50⟩,
  ⟨877, 9, 6, 4, 80⟩,
  ⟨877, 32, 6, 6, 50⟩,
  ⟨877, 33, 6, 6, 80⟩,
  ⟨877, 36, 6, 6, 82⟩,
  ⟨877, 37, 6, 6, 102⟩,
  ⟨877, 40, 6, 6, 82⟩,
  ⟨877, 41, 6, 6, 102⟩,
  ⟨877, 64, 6, 6, 50⟩,
  ⟨877, 65, 6, 6, 80⟩,
  ⟨877, 68, 6, 6, 82⟩,
  ⟨877, 69, 6, 6, 102⟩,
  ⟨877, 72, 6, 6, 82⟩,
  ⟨877, 73, 6, 6, 102⟩,
  ⟨877, 96, 5, 8, 82⟩,
  ⟨877, 97, 4, 8, 100⟩,
  ⟨877, 100, 4, 8, 100⟩,
  ⟨877, 101, 4, 8, 110⟩,
  ⟨877, 104, 4, 8, 100⟩,
  ⟨877, 105, 4, 8, 110⟩,
  ⟨877, 256, 6, 6, 50⟩,
  ⟨877, 257, 6, 6, 80⟩,
  ⟨877, 260, 6, 6, 82⟩,
  ⟨877, 261, 6, 6, 102⟩,
  ⟨877, 264, 6, 6, 82⟩,
  ⟨877, 265, 6, 6, 102⟩,
  ⟨877, 288, 5, 8, 82⟩,
  ⟨877, 289, 4, 8, 100⟩,
  ⟨877, 292, 4, 8, 100⟩,
  ⟨877, 293, 4, 8, 110⟩,
  ⟨877, 296, 4, 8, 100⟩,
  ⟨877, 297, 4, 8, 110⟩,
  ⟨877, 320, 5, 8, 82⟩,
  ⟨877, 321, 4, 8, 100⟩,
  ⟨877, 324, 4, 8, 100⟩,
  ⟨877, 325, 4, 8, 110⟩,
  ⟨877, 328, 4, 8, 100⟩,
  ⟨877, 329, 4, 8, 110⟩,
  ⟨877, 352, 4, 10, 94⟩,
  ⟨877, 353, 4, 10, 104⟩,
  ⟨877, 356, 4, 10, 104⟩,
  ⟨877, 357, 4, 10, 108⟩,
  ⟨877, 360, 4, 10, 104⟩,
  ⟨877, 361, 4, 10, 108⟩,
  ⟨877, 512, 6, 6, 50⟩,
  ⟨877, 513, 6, 6, 80⟩,
  ⟨877, 516, 6, 6, 82⟩,
  ⟨877, 517, 6, 6, 102⟩,
  ⟨877, 520, 6, 6, 82⟩,
  ⟨877, 521, 6, 6, 102⟩,
  ⟨877, 544, 5, 8, 82⟩,
  ⟨877, 545, 4, 8, 100⟩,
  ⟨877, 548, 4, 8, 100⟩,
  ⟨877, 549, 4, 8, 110⟩,
  ⟨877, 552, 4, 8, 100⟩,
  ⟨877, 553, 4, 8, 110⟩,
  ⟨877, 576, 5, 8, 82⟩,
  ⟨877, 577, 4, 8, 100⟩,
  ⟨877, 580, 4, 8, 100⟩,
  ⟨877, 581, 4, 8, 110⟩,
  ⟨877, 584, 4, 8, 100⟩,
  ⟨877, 585, 4, 8, 110⟩,
  ⟨877, 608, 4, 10, 94⟩,
  ⟨877, 609, 4, 10, 104⟩,
  ⟨877, 612, 4, 10, 104⟩,
  ⟨877, 613, 4, 10, 108⟩,
  ⟨877, 616, 4, 10, 104⟩,
  ⟨877, 617, 4, 10, 108⟩,
  ⟨877, 768, 5, 8, 82⟩,
  ⟨877, 769, 4, 8, 100⟩,
  ⟨877, 772, 4, 8, 100⟩,
  ⟨877, 773, 4, 8, 110⟩,
  ⟨877, 776, 4, 8, 100⟩,
  ⟨877, 777, 4, 8, 110⟩,
  ⟨877, 800, 4, 10, 94⟩,
  ⟨877, 801, 4, 10, 104⟩,
  ⟨877, 804, 4, 10, 104⟩]

theorem erdos1011PriceS10A6L5StarRange877J0Keys : erdos1011PriceS10A6L5StarRange877J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange877J0Domain 877 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange877J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange877J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange877J0 {R J : Nat}
    (hR : 877 ≤ R ∧ R < 878) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 805)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange877J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange877J0Keys erdos1011PriceS10A6L5StarRange877J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange877J0
