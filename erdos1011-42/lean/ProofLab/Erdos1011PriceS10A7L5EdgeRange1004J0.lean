import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1004J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 864))
def erdos1011PriceS10A7L5EdgeRange1004J0Table : List Erdos1011PriceWitness := [
  ⟨1004, 4, 4, 4, 38⟩,
  ⟨1004, 8, 4, 4, 38⟩,
  ⟨1004, 32, 4, 4, 38⟩,
  ⟨1004, 36, 4, 6, 60⟩,
  ⟨1004, 40, 4, 6, 60⟩,
  ⟨1004, 64, 4, 4, 38⟩,
  ⟨1004, 68, 4, 6, 60⟩,
  ⟨1004, 72, 4, 6, 60⟩,
  ⟨1004, 96, 4, 6, 60⟩,
  ⟨1004, 100, 4, 6, 78⟩,
  ⟨1004, 104, 4, 6, 78⟩,
  ⟨1004, 128, 4, 4, 38⟩,
  ⟨1004, 132, 4, 6, 60⟩,
  ⟨1004, 136, 4, 6, 60⟩,
  ⟨1004, 160, 4, 6, 60⟩,
  ⟨1004, 164, 4, 6, 78⟩,
  ⟨1004, 168, 4, 6, 78⟩,
  ⟨1004, 192, 4, 6, 60⟩,
  ⟨1004, 196, 4, 6, 78⟩,
  ⟨1004, 200, 4, 6, 78⟩,
  ⟨1004, 224, 4, 8, 78⟩,
  ⟨1004, 228, 4, 8, 90⟩,
  ⟨1004, 232, 4, 8, 90⟩,
  ⟨1004, 256, 4, 4, 38⟩,
  ⟨1004, 260, 4, 6, 60⟩,
  ⟨1004, 264, 4, 6, 60⟩,
  ⟨1004, 288, 4, 6, 60⟩,
  ⟨1004, 292, 4, 6, 78⟩,
  ⟨1004, 296, 4, 6, 78⟩,
  ⟨1004, 320, 4, 6, 60⟩,
  ⟨1004, 324, 4, 6, 78⟩,
  ⟨1004, 328, 4, 6, 78⟩,
  ⟨1004, 352, 4, 8, 78⟩,
  ⟨1004, 356, 4, 8, 90⟩,
  ⟨1004, 360, 4, 8, 90⟩,
  ⟨1004, 384, 4, 6, 60⟩,
  ⟨1004, 388, 4, 6, 78⟩,
  ⟨1004, 392, 4, 6, 78⟩,
  ⟨1004, 416, 4, 8, 78⟩,
  ⟨1004, 420, 4, 8, 90⟩,
  ⟨1004, 424, 4, 8, 90⟩,
  ⟨1004, 448, 4, 8, 78⟩,
  ⟨1004, 452, 4, 8, 90⟩,
  ⟨1004, 456, 4, 8, 90⟩,
  ⟨1004, 480, 3, 10, 89⟩,
  ⟨1004, 484, 3, 11, 96⟩,
  ⟨1004, 488, 3, 11, 96⟩,
  ⟨1004, 512, 4, 4, 38⟩,
  ⟨1004, 516, 4, 6, 60⟩,
  ⟨1004, 520, 4, 6, 60⟩,
  ⟨1004, 544, 4, 6, 60⟩,
  ⟨1004, 548, 4, 6, 78⟩,
  ⟨1004, 552, 4, 6, 78⟩,
  ⟨1004, 576, 4, 6, 60⟩,
  ⟨1004, 580, 4, 6, 78⟩,
  ⟨1004, 584, 4, 6, 78⟩,
  ⟨1004, 608, 4, 8, 78⟩,
  ⟨1004, 612, 4, 8, 90⟩,
  ⟨1004, 616, 4, 8, 90⟩,
  ⟨1004, 640, 4, 6, 60⟩,
  ⟨1004, 644, 4, 6, 78⟩,
  ⟨1004, 648, 4, 6, 78⟩,
  ⟨1004, 672, 4, 8, 78⟩,
  ⟨1004, 676, 4, 8, 90⟩,
  ⟨1004, 680, 4, 8, 90⟩,
  ⟨1004, 704, 4, 8, 78⟩,
  ⟨1004, 708, 4, 8, 90⟩,
  ⟨1004, 712, 4, 8, 90⟩,
  ⟨1004, 736, 3, 10, 89⟩,
  ⟨1004, 740, 3, 11, 96⟩,
  ⟨1004, 744, 3, 11, 96⟩,
  ⟨1004, 768, 4, 6, 60⟩,
  ⟨1004, 772, 4, 6, 78⟩,
  ⟨1004, 776, 4, 6, 78⟩,
  ⟨1004, 800, 4, 8, 78⟩,
  ⟨1004, 804, 4, 8, 90⟩,
  ⟨1004, 808, 4, 8, 90⟩,
  ⟨1004, 832, 4, 8, 78⟩,
  ⟨1004, 836, 4, 8, 90⟩,
  ⟨1004, 840, 4, 8, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange1004J0Keys : erdos1011PriceS10A7L5EdgeRange1004J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1004J0Domain 1004 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1004J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1004J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1004J0 {R J : Nat}
    (hR : 1004 ≤ R ∧ R < 1005) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 864)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1004J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1004J0Keys erdos1011PriceS10A7L5EdgeRange1004J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1004J0
