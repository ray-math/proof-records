import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange949J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 805))
def erdos1011PriceS10A7L5EdgeRange949J0Table : List Erdos1011PriceWitness := [
  ⟨949, 1, 6, 4, 50⟩,
  ⟨949, 4, 6, 2, 48⟩,
  ⟨949, 5, 6, 4, 80⟩,
  ⟨949, 16, 6, 4, 50⟩,
  ⟨949, 20, 6, 4, 80⟩,
  ⟨949, 32, 6, 6, 50⟩,
  ⟨949, 33, 6, 6, 82⟩,
  ⟨949, 36, 6, 6, 80⟩,
  ⟨949, 37, 6, 6, 102⟩,
  ⟨949, 48, 6, 6, 82⟩,
  ⟨949, 52, 6, 6, 102⟩,
  ⟨949, 128, 6, 6, 50⟩,
  ⟨949, 129, 6, 6, 82⟩,
  ⟨949, 132, 6, 6, 80⟩,
  ⟨949, 133, 6, 6, 102⟩,
  ⟨949, 144, 6, 6, 82⟩,
  ⟨949, 148, 6, 6, 102⟩,
  ⟨949, 160, 5, 8, 82⟩,
  ⟨949, 161, 4, 8, 100⟩,
  ⟨949, 164, 4, 8, 100⟩,
  ⟨949, 165, 4, 8, 110⟩,
  ⟨949, 176, 4, 8, 100⟩,
  ⟨949, 180, 4, 8, 110⟩,
  ⟨949, 256, 6, 6, 50⟩,
  ⟨949, 257, 6, 6, 82⟩,
  ⟨949, 260, 6, 6, 80⟩,
  ⟨949, 261, 6, 6, 102⟩,
  ⟨949, 272, 6, 6, 82⟩,
  ⟨949, 276, 6, 6, 102⟩,
  ⟨949, 288, 5, 8, 82⟩,
  ⟨949, 289, 4, 8, 100⟩,
  ⟨949, 292, 4, 8, 100⟩,
  ⟨949, 293, 4, 8, 110⟩,
  ⟨949, 304, 4, 8, 100⟩,
  ⟨949, 308, 4, 8, 110⟩,
  ⟨949, 384, 5, 8, 82⟩,
  ⟨949, 385, 4, 8, 100⟩,
  ⟨949, 388, 4, 8, 100⟩,
  ⟨949, 389, 4, 8, 110⟩,
  ⟨949, 400, 4, 8, 100⟩,
  ⟨949, 404, 4, 8, 110⟩,
  ⟨949, 416, 4, 10, 94⟩,
  ⟨949, 417, 4, 10, 104⟩,
  ⟨949, 420, 4, 10, 104⟩,
  ⟨949, 421, 4, 10, 108⟩,
  ⟨949, 432, 4, 10, 104⟩,
  ⟨949, 436, 4, 10, 108⟩,
  ⟨949, 512, 6, 6, 50⟩,
  ⟨949, 513, 6, 6, 82⟩,
  ⟨949, 516, 6, 6, 80⟩,
  ⟨949, 517, 6, 6, 102⟩,
  ⟨949, 528, 6, 6, 82⟩,
  ⟨949, 532, 6, 6, 102⟩,
  ⟨949, 544, 5, 8, 82⟩,
  ⟨949, 545, 4, 8, 100⟩,
  ⟨949, 548, 4, 8, 100⟩,
  ⟨949, 549, 4, 8, 110⟩,
  ⟨949, 560, 4, 8, 100⟩,
  ⟨949, 564, 4, 8, 110⟩,
  ⟨949, 640, 5, 8, 82⟩,
  ⟨949, 641, 4, 8, 100⟩,
  ⟨949, 644, 4, 8, 100⟩,
  ⟨949, 645, 4, 8, 110⟩,
  ⟨949, 656, 4, 8, 100⟩,
  ⟨949, 660, 4, 8, 110⟩,
  ⟨949, 672, 4, 10, 94⟩,
  ⟨949, 673, 4, 10, 104⟩,
  ⟨949, 676, 4, 10, 104⟩,
  ⟨949, 677, 4, 10, 108⟩,
  ⟨949, 688, 4, 10, 104⟩,
  ⟨949, 692, 4, 10, 108⟩,
  ⟨949, 768, 5, 8, 82⟩,
  ⟨949, 769, 4, 8, 100⟩,
  ⟨949, 772, 4, 8, 100⟩,
  ⟨949, 773, 4, 8, 110⟩,
  ⟨949, 784, 4, 8, 100⟩,
  ⟨949, 788, 4, 8, 110⟩,
  ⟨949, 800, 4, 10, 94⟩,
  ⟨949, 801, 4, 10, 104⟩,
  ⟨949, 804, 4, 10, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange949J0Keys : erdos1011PriceS10A7L5EdgeRange949J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange949J0Domain 949 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange949J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange949J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange949J0 {R J : Nat}
    (hR : 949 ≤ R ∧ R < 950) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 805)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange949J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange949J0Keys erdos1011PriceS10A7L5EdgeRange949J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange949J0
