import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1002J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 834))
def erdos1011PriceS10A6L7EdgeRange1002J0Table : List Erdos1011PriceWitness := [
  ⟨1002, 2, 6, 2, 46⟩,
  ⟨1002, 8, 6, 2, 46⟩,
  ⟨1002, 10, 6, 4, 74⟩,
  ⟨1002, 32, 6, 4, 48⟩,
  ⟨1002, 34, 6, 4, 76⟩,
  ⟨1002, 40, 6, 4, 78⟩,
  ⟨1002, 42, 6, 4, 96⟩,
  ⟨1002, 64, 6, 4, 48⟩,
  ⟨1002, 66, 6, 4, 78⟩,
  ⟨1002, 72, 6, 4, 76⟩,
  ⟨1002, 74, 6, 4, 96⟩,
  ⟨1002, 128, 6, 6, 48⟩,
  ⟨1002, 130, 5, 6, 78⟩,
  ⟨1002, 136, 5, 6, 78⟩,
  ⟨1002, 138, 4, 6, 94⟩,
  ⟨1002, 160, 5, 6, 79⟩,
  ⟨1002, 162, 4, 6, 94⟩,
  ⟨1002, 168, 4, 6, 96⟩,
  ⟨1002, 170, 4, 6, 104⟩,
  ⟨1002, 192, 5, 6, 79⟩,
  ⟨1002, 194, 4, 6, 96⟩,
  ⟨1002, 200, 4, 6, 94⟩,
  ⟨1002, 202, 4, 6, 104⟩,
  ⟨1002, 256, 6, 6, 48⟩,
  ⟨1002, 258, 5, 6, 78⟩,
  ⟨1002, 264, 5, 6, 78⟩,
  ⟨1002, 266, 4, 6, 94⟩,
  ⟨1002, 288, 5, 6, 79⟩,
  ⟨1002, 290, 4, 6, 94⟩,
  ⟨1002, 296, 4, 6, 96⟩,
  ⟨1002, 298, 4, 6, 104⟩,
  ⟨1002, 320, 5, 6, 79⟩,
  ⟨1002, 322, 4, 6, 96⟩,
  ⟨1002, 328, 4, 6, 94⟩,
  ⟨1002, 330, 4, 6, 104⟩,
  ⟨1002, 384, 4, 8, 72⟩,
  ⟨1002, 386, 4, 8, 88⟩,
  ⟨1002, 392, 4, 8, 88⟩,
  ⟨1002, 394, 4, 8, 96⟩,
  ⟨1002, 416, 4, 8, 88⟩,
  ⟨1002, 418, 4, 8, 96⟩,
  ⟨1002, 424, 4, 8, 98⟩,
  ⟨1002, 426, 4, 8, 100⟩,
  ⟨1002, 448, 4, 8, 88⟩,
  ⟨1002, 450, 4, 8, 98⟩,
  ⟨1002, 456, 4, 8, 96⟩,
  ⟨1002, 458, 4, 8, 100⟩,
  ⟨1002, 512, 6, 6, 48⟩,
  ⟨1002, 514, 5, 6, 78⟩,
  ⟨1002, 520, 5, 6, 78⟩,
  ⟨1002, 522, 4, 6, 94⟩,
  ⟨1002, 544, 5, 6, 79⟩,
  ⟨1002, 546, 4, 6, 94⟩,
  ⟨1002, 552, 4, 6, 96⟩,
  ⟨1002, 554, 4, 6, 104⟩,
  ⟨1002, 576, 5, 6, 79⟩,
  ⟨1002, 578, 4, 6, 96⟩,
  ⟨1002, 584, 4, 6, 94⟩,
  ⟨1002, 586, 4, 6, 104⟩,
  ⟨1002, 640, 4, 8, 72⟩,
  ⟨1002, 642, 4, 8, 88⟩,
  ⟨1002, 648, 4, 8, 88⟩,
  ⟨1002, 650, 4, 8, 96⟩,
  ⟨1002, 672, 4, 8, 88⟩,
  ⟨1002, 674, 4, 8, 96⟩,
  ⟨1002, 680, 4, 8, 98⟩,
  ⟨1002, 682, 4, 8, 100⟩,
  ⟨1002, 704, 4, 8, 88⟩,
  ⟨1002, 706, 4, 8, 98⟩,
  ⟨1002, 712, 4, 8, 96⟩,
  ⟨1002, 714, 4, 8, 100⟩,
  ⟨1002, 768, 4, 8, 72⟩,
  ⟨1002, 770, 4, 8, 88⟩,
  ⟨1002, 776, 4, 8, 88⟩,
  ⟨1002, 778, 4, 8, 96⟩,
  ⟨1002, 800, 4, 8, 88⟩,
  ⟨1002, 802, 4, 8, 96⟩,
  ⟨1002, 808, 4, 8, 98⟩,
  ⟨1002, 810, 4, 8, 100⟩,
  ⟨1002, 832, 4, 8, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange1002J0Keys : erdos1011PriceS10A6L7EdgeRange1002J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1002J0Domain 1002 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1002J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1002J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1002J0 {R J : Nat}
    (hR : 1002 ≤ R ∧ R < 1003) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 834)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1002J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1002J0Keys erdos1011PriceS10A6L7EdgeRange1002J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1002J0
