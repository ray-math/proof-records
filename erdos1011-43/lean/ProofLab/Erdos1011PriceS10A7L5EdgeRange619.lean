import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange619Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange619Table : List Erdos1011PriceWitness := [
  ⟨619, 1, 8, 6, 54⟩,
  ⟨619, 2, 8, 6, 54⟩,
  ⟨619, 8, 8, 4, 52⟩,
  ⟨619, 9, 8, 6, 86⟩,
  ⟨619, 10, 8, 6, 86⟩,
  ⟨619, 32, 8, 8, 54⟩,
  ⟨619, 33, 8, 8, 88⟩,
  ⟨619, 34, 8, 8, 88⟩,
  ⟨619, 40, 8, 8, 86⟩,
  ⟨619, 41, 8, 8, 106⟩,
  ⟨619, 42, 8, 8, 106⟩,
  ⟨619, 64, 8, 8, 54⟩,
  ⟨619, 65, 8, 8, 88⟩,
  ⟨619, 66, 8, 8, 88⟩,
  ⟨619, 72, 8, 8, 86⟩,
  ⟨619, 73, 8, 8, 106⟩,
  ⟨619, 74, 8, 8, 106⟩,
  ⟨619, 96, 6, 10, 86⟩,
  ⟨619, 97, 6, 10, 102⟩,
  ⟨619, 98, 6, 10, 102⟩,
  ⟨619, 104, 6, 10, 102⟩,
  ⟨619, 105, 6, 10, 108⟩,
  ⟨619, 106, 6, 10, 108⟩,
  ⟨619, 512, 8, 8, 54⟩,
  ⟨619, 513, 8, 8, 88⟩,
  ⟨619, 514, 8, 8, 88⟩,
  ⟨619, 520, 8, 8, 86⟩,
  ⟨619, 521, 8, 8, 106⟩,
  ⟨619, 522, 8, 8, 106⟩,
  ⟨619, 544, 6, 10, 86⟩,
  ⟨619, 545, 6, 10, 102⟩,
  ⟨619, 546, 6, 10, 102⟩,
  ⟨619, 552, 6, 10, 102⟩,
  ⟨619, 553, 6, 10, 108⟩,
  ⟨619, 554, 6, 10, 108⟩,
  ⟨619, 576, 6, 10, 86⟩,
  ⟨619, 577, 6, 10, 102⟩,
  ⟨619, 578, 6, 10, 102⟩,
  ⟨619, 584, 6, 10, 102⟩,
  ⟨619, 585, 6, 10, 108⟩,
  ⟨619, 586, 6, 10, 108⟩,
  ⟨619, 608, 4, 12, 96⟩,
  ⟨619, 609, 4, 12, 96⟩,
  ⟨619, 610, 4, 12, 96⟩,
  ⟨619, 616, 4, 12, 102⟩,
  ⟨619, 617, 4, 12, 96⟩,
  ⟨619, 618, 4, 12, 96⟩,
  ⟨620, 4, 8, 8, 46⟩,
  ⟨620, 8, 8, 8, 46⟩,
  ⟨620, 32, 8, 8, 46⟩,
  ⟨620, 36, 8, 10, 72⟩,
  ⟨620, 40, 8, 10, 72⟩,
  ⟨620, 64, 8, 8, 46⟩,
  ⟨620, 68, 8, 10, 72⟩,
  ⟨620, 72, 8, 10, 72⟩,
  ⟨620, 96, 8, 10, 72⟩,
  ⟨620, 100, 8, 10, 86⟩,
  ⟨620, 104, 8, 10, 86⟩,
  ⟨620, 512, 8, 8, 46⟩,
  ⟨620, 516, 8, 10, 72⟩,
  ⟨620, 520, 8, 10, 72⟩,
  ⟨620, 544, 8, 10, 72⟩,
  ⟨620, 548, 8, 10, 86⟩,
  ⟨620, 552, 8, 10, 86⟩,
  ⟨620, 576, 8, 10, 72⟩,
  ⟨620, 580, 8, 10, 86⟩,
  ⟨620, 584, 8, 10, 86⟩,
  ⟨620, 608, 6, 12, 82⟩,
  ⟨620, 612, 6, 12, 82⟩,
  ⟨620, 616, 6, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange619Keys : erdos1011PriceS10A7L5EdgeRange619Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange619Domain 619 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange619Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange619Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange619 {R J : Nat}
    (hR : 619 ≤ R ∧ R < 621) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange619Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange619Keys erdos1011PriceS10A7L5EdgeRange619Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange619
