import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange629Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange629Table : List Erdos1011PriceWitness := [
  ⟨629, 1, 8, 6, 54⟩,
  ⟨629, 4, 8, 4, 52⟩,
  ⟨629, 5, 8, 6, 86⟩,
  ⟨629, 16, 8, 6, 54⟩,
  ⟨629, 20, 8, 6, 86⟩,
  ⟨629, 32, 8, 8, 54⟩,
  ⟨629, 33, 8, 8, 88⟩,
  ⟨629, 36, 8, 8, 86⟩,
  ⟨629, 37, 8, 8, 106⟩,
  ⟨629, 48, 8, 8, 88⟩,
  ⟨629, 52, 8, 8, 106⟩,
  ⟨629, 64, 8, 8, 54⟩,
  ⟨629, 65, 8, 8, 88⟩,
  ⟨629, 68, 8, 8, 86⟩,
  ⟨629, 69, 8, 8, 106⟩,
  ⟨629, 80, 8, 8, 88⟩,
  ⟨629, 84, 8, 8, 106⟩,
  ⟨629, 96, 6, 10, 86⟩,
  ⟨629, 97, 6, 10, 102⟩,
  ⟨629, 100, 6, 10, 102⟩,
  ⟨629, 101, 6, 10, 108⟩,
  ⟨629, 112, 6, 10, 102⟩,
  ⟨629, 116, 6, 10, 108⟩,
  ⟨629, 512, 8, 8, 54⟩,
  ⟨629, 513, 8, 8, 88⟩,
  ⟨629, 516, 8, 8, 86⟩,
  ⟨629, 517, 8, 8, 106⟩,
  ⟨629, 528, 8, 8, 88⟩,
  ⟨629, 532, 8, 8, 106⟩,
  ⟨629, 544, 6, 10, 86⟩,
  ⟨629, 545, 6, 10, 102⟩,
  ⟨629, 548, 6, 10, 102⟩,
  ⟨629, 549, 6, 10, 108⟩,
  ⟨629, 560, 6, 10, 102⟩,
  ⟨629, 564, 6, 10, 108⟩,
  ⟨629, 576, 6, 10, 86⟩,
  ⟨629, 577, 6, 10, 102⟩,
  ⟨629, 580, 6, 10, 102⟩,
  ⟨629, 581, 6, 10, 108⟩,
  ⟨629, 592, 6, 10, 102⟩,
  ⟨629, 596, 6, 10, 108⟩,
  ⟨629, 608, 4, 12, 96⟩,
  ⟨629, 609, 4, 12, 96⟩,
  ⟨629, 612, 4, 12, 102⟩,
  ⟨629, 613, 4, 12, 96⟩,
  ⟨629, 624, 4, 12, 96⟩,
  ⟨629, 628, 4, 12, 96⟩]

theorem erdos1011PriceS10A7L5EdgeRange629Keys : erdos1011PriceS10A7L5EdgeRange629Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange629Domain 629 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange629Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange629Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange629 {R J : Nat}
    (hR : 629 ≤ R ∧ R < 630) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange629Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange629Keys erdos1011PriceS10A7L5EdgeRange629Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange629
