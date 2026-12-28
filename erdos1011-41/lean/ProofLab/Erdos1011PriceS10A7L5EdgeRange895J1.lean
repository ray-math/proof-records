import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange895J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (357 ≤ J ∧ J < 842))
def erdos1011PriceS10A7L5EdgeRange895J1Table : List Erdos1011PriceWitness := [
  ⟨895, 357, 2, 10, 116⟩,
  ⟨895, 360, 3, 8, 102⟩,
  ⟨895, 361, 2, 10, 116⟩,
  ⟨895, 362, 2, 10, 116⟩,
  ⟨895, 368, 3, 8, 102⟩,
  ⟨895, 370, 2, 10, 116⟩,
  ⟨895, 372, 2, 10, 116⟩,
  ⟨895, 512, 3, 3, 36⟩,
  ⟨895, 513, 3, 5, 60⟩,
  ⟨895, 514, 3, 5, 60⟩,
  ⟨895, 516, 3, 5, 60⟩,
  ⟨895, 517, 3, 7, 82⟩,
  ⟨895, 520, 3, 5, 60⟩,
  ⟨895, 521, 3, 7, 82⟩,
  ⟨895, 522, 3, 7, 82⟩,
  ⟨895, 528, 3, 5, 60⟩,
  ⟨895, 530, 3, 7, 82⟩,
  ⟨895, 532, 3, 7, 82⟩,
  ⟨895, 544, 3, 5, 60⟩,
  ⟨895, 545, 3, 7, 82⟩,
  ⟨895, 546, 3, 7, 82⟩,
  ⟨895, 548, 3, 7, 82⟩,
  ⟨895, 549, 3, 8, 101⟩,
  ⟨895, 552, 3, 7, 82⟩,
  ⟨895, 553, 3, 8, 101⟩,
  ⟨895, 554, 3, 8, 101⟩,
  ⟨895, 560, 3, 7, 82⟩,
  ⟨895, 562, 3, 8, 101⟩,
  ⟨895, 564, 3, 8, 101⟩,
  ⟨895, 576, 3, 5, 60⟩,
  ⟨895, 577, 3, 7, 82⟩,
  ⟨895, 578, 3, 7, 82⟩,
  ⟨895, 580, 3, 7, 82⟩,
  ⟨895, 581, 3, 8, 101⟩,
  ⟨895, 584, 3, 7, 82⟩,
  ⟨895, 585, 3, 8, 101⟩,
  ⟨895, 586, 3, 8, 101⟩,
  ⟨895, 592, 3, 7, 82⟩,
  ⟨895, 594, 3, 8, 101⟩,
  ⟨895, 596, 3, 8, 101⟩,
  ⟨895, 608, 3, 7, 82⟩,
  ⟨895, 609, 3, 8, 102⟩,
  ⟨895, 610, 3, 8, 102⟩,
  ⟨895, 612, 3, 8, 102⟩,
  ⟨895, 613, 2, 10, 116⟩,
  ⟨895, 616, 3, 8, 102⟩,
  ⟨895, 617, 2, 10, 116⟩,
  ⟨895, 618, 2, 10, 116⟩,
  ⟨895, 624, 3, 8, 102⟩,
  ⟨895, 626, 2, 10, 116⟩,
  ⟨895, 628, 2, 10, 116⟩,
  ⟨895, 768, 3, 5, 60⟩,
  ⟨895, 769, 3, 7, 82⟩,
  ⟨895, 770, 3, 7, 82⟩,
  ⟨895, 772, 3, 7, 82⟩,
  ⟨895, 773, 3, 8, 101⟩,
  ⟨895, 776, 3, 7, 82⟩,
  ⟨895, 777, 3, 8, 101⟩,
  ⟨895, 778, 3, 8, 101⟩,
  ⟨895, 784, 3, 7, 82⟩,
  ⟨895, 786, 3, 8, 101⟩,
  ⟨895, 788, 3, 8, 101⟩,
  ⟨895, 800, 3, 7, 82⟩,
  ⟨895, 801, 3, 8, 102⟩,
  ⟨895, 802, 3, 8, 102⟩,
  ⟨895, 804, 3, 8, 102⟩,
  ⟨895, 805, 2, 10, 116⟩,
  ⟨895, 808, 3, 8, 102⟩,
  ⟨895, 809, 2, 10, 116⟩,
  ⟨895, 810, 2, 10, 116⟩,
  ⟨895, 816, 3, 8, 102⟩,
  ⟨895, 818, 2, 10, 116⟩,
  ⟨895, 820, 2, 10, 116⟩,
  ⟨895, 832, 3, 7, 82⟩,
  ⟨895, 833, 3, 8, 102⟩,
  ⟨895, 834, 3, 8, 102⟩,
  ⟨895, 836, 3, 8, 102⟩,
  ⟨895, 837, 2, 10, 116⟩,
  ⟨895, 840, 3, 8, 102⟩,
  ⟨895, 841, 2, 10, 116⟩]

theorem erdos1011PriceS10A7L5EdgeRange895J1Keys : erdos1011PriceS10A7L5EdgeRange895J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange895J1Domain 895 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange895J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange895J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange895J1 {R J : Nat}
    (hR : 895 ≤ R ∧ R < 896) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 357 ≤ J ∧ J < 842)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange895J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange895J1Keys erdos1011PriceS10A7L5EdgeRange895J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange895J1
