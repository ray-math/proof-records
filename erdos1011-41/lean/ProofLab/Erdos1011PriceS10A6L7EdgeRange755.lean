import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange755Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange755Table : List Erdos1011PriceWitness := [
  ⟨755, 1, 6, 6, 42⟩,
  ⟨755, 2, 6, 4, 42⟩,
  ⟨755, 16, 6, 4, 42⟩,
  ⟨755, 17, 4, 6, 72⟩,
  ⟨755, 18, 4, 6, 72⟩,
  ⟨755, 32, 6, 6, 42⟩,
  ⟨755, 33, 4, 6, 72⟩,
  ⟨755, 34, 4, 6, 72⟩,
  ⟨755, 64, 6, 6, 42⟩,
  ⟨755, 66, 4, 6, 72⟩,
  ⟨755, 80, 4, 6, 72⟩,
  ⟨755, 82, 4, 6, 88⟩,
  ⟨755, 128, 6, 6, 42⟩,
  ⟨755, 129, 4, 6, 72⟩,
  ⟨755, 130, 4, 6, 72⟩,
  ⟨755, 144, 4, 6, 72⟩,
  ⟨755, 145, 4, 8, 88⟩,
  ⟨755, 146, 4, 6, 88⟩,
  ⟨755, 160, 4, 6, 72⟩,
  ⟨755, 161, 4, 8, 88⟩,
  ⟨755, 162, 4, 8, 88⟩,
  ⟨755, 192, 4, 6, 72⟩,
  ⟨755, 194, 4, 8, 88⟩,
  ⟨755, 208, 4, 8, 88⟩,
  ⟨755, 210, 4, 8, 98⟩,
  ⟨755, 512, 6, 6, 42⟩,
  ⟨755, 513, 4, 6, 72⟩,
  ⟨755, 514, 4, 6, 72⟩,
  ⟨755, 528, 4, 6, 72⟩,
  ⟨755, 529, 4, 8, 88⟩,
  ⟨755, 530, 4, 6, 88⟩,
  ⟨755, 544, 4, 6, 72⟩,
  ⟨755, 545, 4, 8, 88⟩,
  ⟨755, 546, 4, 8, 88⟩,
  ⟨755, 576, 4, 6, 72⟩,
  ⟨755, 578, 4, 8, 88⟩,
  ⟨755, 592, 4, 8, 88⟩,
  ⟨755, 594, 4, 8, 98⟩,
  ⟨755, 640, 4, 6, 72⟩,
  ⟨755, 641, 4, 8, 88⟩,
  ⟨755, 642, 4, 8, 88⟩,
  ⟨755, 656, 4, 8, 88⟩,
  ⟨755, 657, 4, 10, 100⟩,
  ⟨755, 658, 4, 8, 98⟩,
  ⟨755, 672, 4, 8, 88⟩,
  ⟨755, 673, 4, 10, 100⟩,
  ⟨755, 674, 4, 10, 100⟩,
  ⟨755, 704, 4, 8, 88⟩,
  ⟨755, 706, 4, 10, 100⟩,
  ⟨755, 720, 4, 10, 100⟩,
  ⟨755, 722, 4, 10, 104⟩]

theorem erdos1011PriceS10A6L7EdgeRange755Keys : erdos1011PriceS10A6L7EdgeRange755Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange755Domain 755 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange755Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange755Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange755 {R J : Nat}
    (hR : 755 ≤ R ∧ R < 756) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange755Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange755Keys erdos1011PriceS10A6L7EdgeRange755Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange755
