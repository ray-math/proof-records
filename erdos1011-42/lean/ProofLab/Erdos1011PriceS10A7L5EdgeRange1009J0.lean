import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1009J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 864))
def erdos1011PriceS10A7L5EdgeRange1009J0Table : List Erdos1011PriceWitness := [
  ⟨1009, 1, 4, 4, 38⟩,
  ⟨1009, 16, 4, 4, 38⟩,
  ⟨1009, 32, 4, 4, 38⟩,
  ⟨1009, 33, 4, 6, 60⟩,
  ⟨1009, 48, 4, 6, 60⟩,
  ⟨1009, 64, 4, 4, 38⟩,
  ⟨1009, 65, 4, 6, 60⟩,
  ⟨1009, 80, 4, 6, 60⟩,
  ⟨1009, 96, 4, 6, 60⟩,
  ⟨1009, 97, 4, 6, 78⟩,
  ⟨1009, 112, 4, 6, 78⟩,
  ⟨1009, 128, 4, 4, 38⟩,
  ⟨1009, 129, 4, 6, 60⟩,
  ⟨1009, 144, 4, 6, 60⟩,
  ⟨1009, 160, 4, 6, 60⟩,
  ⟨1009, 161, 4, 6, 78⟩,
  ⟨1009, 176, 4, 6, 78⟩,
  ⟨1009, 192, 4, 6, 60⟩,
  ⟨1009, 193, 4, 6, 78⟩,
  ⟨1009, 208, 4, 6, 78⟩,
  ⟨1009, 224, 4, 8, 78⟩,
  ⟨1009, 225, 4, 8, 90⟩,
  ⟨1009, 240, 4, 8, 90⟩,
  ⟨1009, 256, 4, 4, 38⟩,
  ⟨1009, 257, 4, 6, 60⟩,
  ⟨1009, 272, 4, 6, 60⟩,
  ⟨1009, 288, 4, 6, 60⟩,
  ⟨1009, 289, 4, 6, 78⟩,
  ⟨1009, 304, 4, 6, 78⟩,
  ⟨1009, 320, 4, 6, 60⟩,
  ⟨1009, 321, 4, 6, 78⟩,
  ⟨1009, 336, 4, 6, 78⟩,
  ⟨1009, 352, 4, 8, 78⟩,
  ⟨1009, 353, 4, 8, 90⟩,
  ⟨1009, 368, 4, 8, 90⟩,
  ⟨1009, 384, 4, 6, 60⟩,
  ⟨1009, 385, 4, 6, 78⟩,
  ⟨1009, 400, 4, 6, 78⟩,
  ⟨1009, 416, 4, 8, 78⟩,
  ⟨1009, 417, 4, 8, 90⟩,
  ⟨1009, 432, 4, 8, 90⟩,
  ⟨1009, 448, 4, 8, 78⟩,
  ⟨1009, 449, 4, 8, 90⟩,
  ⟨1009, 464, 4, 8, 90⟩,
  ⟨1009, 480, 3, 10, 89⟩,
  ⟨1009, 481, 3, 11, 96⟩,
  ⟨1009, 496, 3, 11, 96⟩,
  ⟨1009, 512, 4, 4, 38⟩,
  ⟨1009, 513, 4, 6, 60⟩,
  ⟨1009, 528, 4, 6, 60⟩,
  ⟨1009, 544, 4, 6, 60⟩,
  ⟨1009, 545, 4, 6, 78⟩,
  ⟨1009, 560, 4, 6, 78⟩,
  ⟨1009, 576, 4, 6, 60⟩,
  ⟨1009, 577, 4, 6, 78⟩,
  ⟨1009, 592, 4, 6, 78⟩,
  ⟨1009, 608, 4, 8, 78⟩,
  ⟨1009, 609, 4, 8, 90⟩,
  ⟨1009, 624, 4, 8, 90⟩,
  ⟨1009, 640, 4, 6, 60⟩,
  ⟨1009, 641, 4, 6, 78⟩,
  ⟨1009, 656, 4, 6, 78⟩,
  ⟨1009, 672, 4, 8, 78⟩,
  ⟨1009, 673, 4, 8, 90⟩,
  ⟨1009, 688, 4, 8, 90⟩,
  ⟨1009, 704, 4, 8, 78⟩,
  ⟨1009, 705, 4, 8, 90⟩,
  ⟨1009, 720, 4, 8, 90⟩,
  ⟨1009, 736, 3, 10, 89⟩,
  ⟨1009, 737, 3, 11, 96⟩,
  ⟨1009, 752, 3, 11, 96⟩,
  ⟨1009, 768, 4, 6, 60⟩,
  ⟨1009, 769, 4, 6, 78⟩,
  ⟨1009, 784, 4, 6, 78⟩,
  ⟨1009, 800, 4, 8, 78⟩,
  ⟨1009, 801, 4, 8, 90⟩,
  ⟨1009, 816, 4, 8, 90⟩,
  ⟨1009, 832, 4, 8, 78⟩,
  ⟨1009, 833, 4, 8, 90⟩,
  ⟨1009, 848, 4, 8, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange1009J0Keys : erdos1011PriceS10A7L5EdgeRange1009J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1009J0Domain 1009 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1009J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1009J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1009J0 {R J : Nat}
    (hR : 1009 ≤ R ∧ R < 1010) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 864)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1009J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1009J0Keys erdos1011PriceS10A7L5EdgeRange1009J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1009J0
