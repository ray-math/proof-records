import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange755Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange755Table : List Erdos1011PriceWitness := [
  ⟨755, 1, 6, 6, 42⟩,
  ⟨755, 2, 6, 4, 42⟩,
  ⟨755, 16, 6, 4, 42⟩,
  ⟨755, 18, 4, 6, 72⟩,
  ⟨755, 32, 6, 6, 42⟩,
  ⟨755, 33, 4, 6, 72⟩,
  ⟨755, 34, 4, 6, 72⟩,
  ⟨755, 48, 4, 6, 72⟩,
  ⟨755, 50, 4, 6, 88⟩,
  ⟨755, 64, 6, 6, 42⟩,
  ⟨755, 65, 4, 6, 72⟩,
  ⟨755, 66, 4, 6, 72⟩,
  ⟨755, 80, 4, 6, 72⟩,
  ⟨755, 82, 4, 6, 88⟩,
  ⟨755, 96, 4, 6, 72⟩,
  ⟨755, 97, 4, 8, 88⟩,
  ⟨755, 98, 4, 8, 88⟩,
  ⟨755, 112, 4, 8, 88⟩,
  ⟨755, 114, 4, 8, 98⟩,
  ⟨755, 128, 6, 6, 42⟩,
  ⟨755, 129, 4, 6, 72⟩,
  ⟨755, 130, 4, 6, 72⟩,
  ⟨755, 144, 4, 6, 72⟩,
  ⟨755, 146, 4, 6, 88⟩,
  ⟨755, 160, 4, 6, 72⟩,
  ⟨755, 161, 4, 8, 88⟩,
  ⟨755, 162, 4, 8, 88⟩,
  ⟨755, 176, 4, 8, 88⟩,
  ⟨755, 178, 4, 8, 98⟩,
  ⟨755, 192, 4, 6, 72⟩,
  ⟨755, 193, 4, 8, 88⟩,
  ⟨755, 194, 4, 8, 88⟩,
  ⟨755, 208, 4, 8, 88⟩,
  ⟨755, 210, 4, 8, 98⟩,
  ⟨755, 224, 4, 8, 88⟩,
  ⟨755, 225, 4, 10, 100⟩,
  ⟨755, 226, 4, 10, 100⟩,
  ⟨755, 240, 4, 10, 100⟩,
  ⟨755, 242, 4, 10, 104⟩,
  ⟨755, 512, 6, 6, 42⟩,
  ⟨755, 513, 4, 6, 72⟩,
  ⟨755, 514, 4, 6, 72⟩,
  ⟨755, 528, 4, 6, 72⟩,
  ⟨755, 530, 4, 6, 88⟩,
  ⟨755, 544, 4, 6, 72⟩,
  ⟨755, 545, 4, 8, 88⟩,
  ⟨755, 546, 4, 8, 88⟩,
  ⟨755, 560, 4, 8, 88⟩,
  ⟨755, 562, 4, 8, 98⟩,
  ⟨755, 576, 4, 6, 72⟩,
  ⟨755, 577, 4, 8, 88⟩,
  ⟨755, 578, 4, 8, 88⟩,
  ⟨755, 592, 4, 8, 88⟩,
  ⟨755, 594, 4, 8, 98⟩,
  ⟨755, 608, 4, 8, 88⟩,
  ⟨755, 609, 4, 10, 100⟩,
  ⟨755, 610, 4, 10, 100⟩,
  ⟨755, 624, 4, 10, 100⟩,
  ⟨755, 626, 4, 10, 104⟩,
  ⟨755, 640, 4, 6, 72⟩,
  ⟨755, 641, 4, 8, 88⟩,
  ⟨755, 642, 4, 8, 88⟩,
  ⟨755, 656, 4, 8, 88⟩,
  ⟨755, 658, 4, 8, 98⟩,
  ⟨755, 672, 4, 8, 88⟩,
  ⟨755, 673, 4, 10, 100⟩,
  ⟨755, 674, 4, 10, 100⟩,
  ⟨755, 688, 4, 10, 100⟩,
  ⟨755, 690, 4, 10, 104⟩,
  ⟨755, 704, 4, 8, 88⟩,
  ⟨755, 705, 4, 10, 100⟩,
  ⟨755, 706, 4, 10, 100⟩,
  ⟨755, 720, 4, 10, 100⟩,
  ⟨755, 722, 4, 10, 104⟩,
  ⟨755, 736, 4, 10, 100⟩,
  ⟨755, 737, 2, 12, 102⟩,
  ⟨755, 738, 2, 12, 104⟩,
  ⟨755, 752, 2, 12, 104⟩,
  ⟨755, 754, 2, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange755Keys : erdos1011PriceS10A7L5EdgeRange755Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange755Domain 755 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange755Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange755Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange755 {R J : Nat}
    (hR : 755 ≤ R ∧ R < 756) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange755Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange755Keys erdos1011PriceS10A7L5EdgeRange755Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange755
