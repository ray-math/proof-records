import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange694Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange694Table : List Erdos1011PriceWitness := [
  ⟨694, 2, 8, 6, 54⟩,
  ⟨694, 4, 8, 6, 54⟩,
  ⟨694, 16, 8, 4, 52⟩,
  ⟨694, 18, 8, 6, 86⟩,
  ⟨694, 20, 8, 6, 86⟩,
  ⟨694, 32, 8, 8, 54⟩,
  ⟨694, 34, 8, 8, 88⟩,
  ⟨694, 36, 8, 8, 88⟩,
  ⟨694, 48, 8, 8, 86⟩,
  ⟨694, 50, 8, 8, 106⟩,
  ⟨694, 52, 8, 8, 106⟩,
  ⟨694, 128, 8, 8, 54⟩,
  ⟨694, 130, 8, 8, 88⟩,
  ⟨694, 132, 8, 8, 88⟩,
  ⟨694, 144, 8, 8, 86⟩,
  ⟨694, 146, 8, 8, 106⟩,
  ⟨694, 148, 8, 8, 106⟩,
  ⟨694, 160, 6, 10, 86⟩,
  ⟨694, 162, 6, 10, 102⟩,
  ⟨694, 164, 6, 10, 102⟩,
  ⟨694, 176, 6, 10, 102⟩,
  ⟨694, 178, 6, 10, 108⟩,
  ⟨694, 180, 6, 10, 108⟩,
  ⟨694, 512, 8, 8, 54⟩,
  ⟨694, 514, 8, 8, 88⟩,
  ⟨694, 516, 8, 8, 88⟩,
  ⟨694, 528, 8, 8, 86⟩,
  ⟨694, 530, 8, 8, 106⟩,
  ⟨694, 532, 8, 8, 106⟩,
  ⟨694, 544, 6, 10, 86⟩,
  ⟨694, 546, 6, 10, 102⟩,
  ⟨694, 548, 6, 10, 102⟩,
  ⟨694, 560, 6, 10, 102⟩,
  ⟨694, 562, 6, 10, 108⟩,
  ⟨694, 564, 6, 10, 108⟩,
  ⟨694, 640, 6, 10, 86⟩,
  ⟨694, 642, 6, 10, 102⟩,
  ⟨694, 644, 6, 10, 102⟩,
  ⟨694, 656, 6, 10, 102⟩,
  ⟨694, 658, 6, 10, 108⟩,
  ⟨694, 660, 6, 10, 108⟩,
  ⟨694, 672, 4, 12, 96⟩,
  ⟨694, 674, 4, 12, 96⟩,
  ⟨694, 676, 4, 12, 96⟩,
  ⟨694, 688, 4, 12, 102⟩,
  ⟨694, 690, 4, 12, 96⟩,
  ⟨694, 692, 4, 12, 96⟩]

theorem erdos1011PriceS10A7L5EdgeRange694Keys : erdos1011PriceS10A7L5EdgeRange694Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange694Domain 694 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange694Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange694Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange694 {R J : Nat}
    (hR : 694 ≤ R ∧ R < 695) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange694Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange694Keys erdos1011PriceS10A7L5EdgeRange694Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange694
