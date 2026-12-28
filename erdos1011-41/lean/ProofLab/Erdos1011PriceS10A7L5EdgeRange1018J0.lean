import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1018J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 426))
def erdos1011PriceS10A7L5EdgeRange1018J0Table : List Erdos1011PriceWitness := [
  ⟨1018, 2, 4, 0, 40⟩,
  ⟨1018, 8, 4, 2, 42⟩,
  ⟨1018, 10, 4, 2, 66⟩,
  ⟨1018, 16, 4, 2, 42⟩,
  ⟨1018, 18, 4, 2, 66⟩,
  ⟨1018, 32, 4, 4, 42⟩,
  ⟨1018, 34, 4, 4, 66⟩,
  ⟨1018, 40, 4, 4, 68⟩,
  ⟨1018, 42, 4, 4, 86⟩,
  ⟨1018, 48, 4, 4, 68⟩,
  ⟨1018, 50, 4, 4, 86⟩,
  ⟨1018, 64, 4, 4, 42⟩,
  ⟨1018, 66, 4, 4, 66⟩,
  ⟨1018, 72, 4, 4, 68⟩,
  ⟨1018, 74, 4, 4, 86⟩,
  ⟨1018, 80, 4, 4, 68⟩,
  ⟨1018, 82, 4, 4, 86⟩,
  ⟨1018, 96, 4, 6, 68⟩,
  ⟨1018, 98, 4, 6, 86⟩,
  ⟨1018, 104, 4, 6, 88⟩,
  ⟨1018, 106, 4, 6, 100⟩,
  ⟨1018, 112, 4, 6, 88⟩,
  ⟨1018, 114, 4, 6, 100⟩,
  ⟨1018, 128, 4, 4, 42⟩,
  ⟨1018, 130, 4, 4, 66⟩,
  ⟨1018, 136, 4, 4, 68⟩,
  ⟨1018, 138, 4, 4, 86⟩,
  ⟨1018, 144, 4, 4, 68⟩,
  ⟨1018, 146, 4, 4, 86⟩,
  ⟨1018, 160, 4, 6, 68⟩,
  ⟨1018, 162, 4, 6, 86⟩,
  ⟨1018, 168, 4, 6, 88⟩,
  ⟨1018, 170, 4, 6, 100⟩,
  ⟨1018, 176, 4, 6, 88⟩,
  ⟨1018, 178, 4, 6, 100⟩,
  ⟨1018, 192, 4, 6, 68⟩,
  ⟨1018, 194, 4, 6, 86⟩,
  ⟨1018, 200, 4, 6, 88⟩,
  ⟨1018, 202, 4, 6, 100⟩,
  ⟨1018, 208, 4, 6, 88⟩,
  ⟨1018, 210, 4, 6, 100⟩,
  ⟨1018, 224, 3, 8, 87⟩,
  ⟨1018, 226, 3, 8, 98⟩,
  ⟨1018, 232, 3, 9, 99⟩,
  ⟨1018, 234, 3, 9, 106⟩,
  ⟨1018, 240, 3, 9, 99⟩,
  ⟨1018, 242, 3, 9, 106⟩,
  ⟨1018, 256, 4, 4, 42⟩,
  ⟨1018, 258, 4, 4, 66⟩,
  ⟨1018, 264, 4, 4, 68⟩,
  ⟨1018, 266, 4, 4, 86⟩,
  ⟨1018, 272, 4, 4, 68⟩,
  ⟨1018, 274, 4, 4, 86⟩,
  ⟨1018, 288, 4, 6, 68⟩,
  ⟨1018, 290, 4, 6, 86⟩,
  ⟨1018, 296, 4, 6, 88⟩,
  ⟨1018, 298, 4, 6, 100⟩,
  ⟨1018, 304, 4, 6, 88⟩,
  ⟨1018, 306, 4, 6, 100⟩,
  ⟨1018, 320, 4, 6, 68⟩,
  ⟨1018, 322, 4, 6, 86⟩,
  ⟨1018, 328, 4, 6, 88⟩,
  ⟨1018, 330, 4, 6, 100⟩,
  ⟨1018, 336, 4, 6, 88⟩,
  ⟨1018, 338, 4, 6, 100⟩,
  ⟨1018, 352, 3, 8, 87⟩,
  ⟨1018, 354, 3, 8, 98⟩,
  ⟨1018, 360, 3, 9, 99⟩,
  ⟨1018, 362, 3, 9, 106⟩,
  ⟨1018, 368, 3, 9, 99⟩,
  ⟨1018, 370, 3, 9, 106⟩,
  ⟨1018, 384, 4, 6, 68⟩,
  ⟨1018, 386, 4, 6, 86⟩,
  ⟨1018, 392, 4, 6, 88⟩,
  ⟨1018, 394, 4, 6, 100⟩,
  ⟨1018, 400, 4, 6, 88⟩,
  ⟨1018, 402, 4, 6, 100⟩,
  ⟨1018, 416, 3, 8, 87⟩,
  ⟨1018, 418, 3, 8, 98⟩,
  ⟨1018, 424, 3, 9, 99⟩]

theorem erdos1011PriceS10A7L5EdgeRange1018J0Keys : erdos1011PriceS10A7L5EdgeRange1018J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1018J0Domain 1018 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1018J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1018J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1018J0 {R J : Nat}
    (hR : 1018 ≤ R ∧ R < 1019) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 426)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1018J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1018J0Keys erdos1011PriceS10A7L5EdgeRange1018J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1018J0
