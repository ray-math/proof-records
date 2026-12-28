import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange826Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange826Table : List Erdos1011PriceWitness := [
  ⟨826, 2, 8, 4, 52⟩,
  ⟨826, 8, 8, 6, 54⟩,
  ⟨826, 10, 8, 6, 86⟩,
  ⟨826, 16, 8, 6, 54⟩,
  ⟨826, 18, 8, 6, 86⟩,
  ⟨826, 32, 8, 8, 54⟩,
  ⟨826, 34, 8, 8, 86⟩,
  ⟨826, 40, 8, 8, 88⟩,
  ⟨826, 42, 8, 8, 106⟩,
  ⟨826, 48, 8, 8, 88⟩,
  ⟨826, 50, 8, 8, 106⟩,
  ⟨826, 256, 8, 8, 54⟩,
  ⟨826, 258, 8, 8, 86⟩,
  ⟨826, 264, 8, 8, 88⟩,
  ⟨826, 266, 8, 8, 106⟩,
  ⟨826, 272, 8, 8, 88⟩,
  ⟨826, 274, 8, 8, 106⟩,
  ⟨826, 288, 6, 10, 86⟩,
  ⟨826, 290, 6, 10, 102⟩,
  ⟨826, 296, 6, 10, 102⟩,
  ⟨826, 298, 6, 10, 108⟩,
  ⟨826, 304, 6, 10, 102⟩,
  ⟨826, 306, 6, 10, 108⟩,
  ⟨826, 512, 8, 8, 54⟩,
  ⟨826, 514, 8, 8, 86⟩,
  ⟨826, 520, 8, 8, 88⟩,
  ⟨826, 522, 8, 8, 106⟩,
  ⟨826, 528, 8, 8, 88⟩,
  ⟨826, 530, 8, 8, 106⟩,
  ⟨826, 544, 6, 10, 86⟩,
  ⟨826, 546, 6, 10, 102⟩,
  ⟨826, 552, 6, 10, 102⟩,
  ⟨826, 554, 6, 10, 108⟩,
  ⟨826, 560, 6, 10, 102⟩,
  ⟨826, 562, 6, 10, 108⟩,
  ⟨826, 768, 6, 10, 86⟩,
  ⟨826, 770, 6, 10, 102⟩,
  ⟨826, 776, 6, 10, 102⟩,
  ⟨826, 778, 6, 10, 108⟩,
  ⟨826, 784, 6, 10, 102⟩,
  ⟨826, 786, 6, 10, 108⟩,
  ⟨826, 800, 4, 12, 96⟩,
  ⟨826, 802, 4, 12, 102⟩,
  ⟨826, 808, 4, 12, 96⟩,
  ⟨826, 810, 4, 12, 96⟩,
  ⟨826, 816, 4, 12, 96⟩,
  ⟨826, 818, 4, 12, 96⟩]

theorem erdos1011PriceS10A7L5EdgeRange826Keys : erdos1011PriceS10A7L5EdgeRange826Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange826Domain 826 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange826Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange826Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange826 {R J : Nat}
    (hR : 826 ≤ R ∧ R < 827) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange826Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange826Keys erdos1011PriceS10A7L5EdgeRange826Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange826
