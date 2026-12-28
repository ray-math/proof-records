import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange631Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange631Table : List Erdos1011PriceWitness := [
  ⟨631, 1, 6, 6, 52⟩,
  ⟨631, 2, 6, 6, 52⟩,
  ⟨631, 4, 6, 4, 52⟩,
  ⟨631, 5, 6, 6, 84⟩,
  ⟨631, 16, 6, 4, 52⟩,
  ⟨631, 17, 6, 6, 84⟩,
  ⟨631, 18, 6, 6, 84⟩,
  ⟨631, 20, 6, 6, 84⟩,
  ⟨631, 21, 6, 8, 106⟩,
  ⟨631, 32, 6, 6, 52⟩,
  ⟨631, 33, 6, 8, 84⟩,
  ⟨631, 34, 6, 8, 84⟩,
  ⟨631, 36, 6, 6, 84⟩,
  ⟨631, 37, 6, 8, 106⟩,
  ⟨631, 64, 6, 6, 52⟩,
  ⟨631, 66, 6, 8, 84⟩,
  ⟨631, 68, 6, 6, 84⟩,
  ⟨631, 80, 6, 6, 84⟩,
  ⟨631, 82, 6, 8, 106⟩,
  ⟨631, 84, 6, 8, 106⟩,
  ⟨631, 512, 6, 6, 52⟩,
  ⟨631, 513, 6, 8, 84⟩,
  ⟨631, 514, 6, 8, 84⟩,
  ⟨631, 516, 6, 6, 84⟩,
  ⟨631, 517, 6, 8, 106⟩,
  ⟨631, 528, 6, 6, 84⟩,
  ⟨631, 529, 6, 8, 106⟩,
  ⟨631, 530, 6, 8, 106⟩,
  ⟨631, 532, 6, 8, 106⟩,
  ⟨631, 533, 5, 10, 120⟩,
  ⟨631, 544, 6, 8, 84⟩,
  ⟨631, 545, 4, 10, 106⟩,
  ⟨631, 546, 4, 10, 104⟩,
  ⟨631, 548, 6, 8, 106⟩,
  ⟨631, 549, 4, 10, 116⟩,
  ⟨631, 576, 6, 8, 84⟩,
  ⟨631, 578, 4, 10, 106⟩,
  ⟨631, 580, 6, 8, 106⟩,
  ⟨631, 592, 6, 8, 106⟩,
  ⟨631, 594, 4, 10, 116⟩,
  ⟨631, 596, 5, 10, 120⟩,
  ⟨632, 8, 8, 8, 46⟩,
  ⟨632, 16, 8, 8, 46⟩,
  ⟨632, 32, 8, 8, 46⟩,
  ⟨632, 40, 8, 10, 72⟩,
  ⟨632, 64, 8, 8, 46⟩,
  ⟨632, 72, 8, 8, 72⟩,
  ⟨632, 80, 8, 10, 72⟩,
  ⟨632, 512, 8, 8, 46⟩,
  ⟨632, 520, 8, 10, 72⟩,
  ⟨632, 528, 8, 10, 72⟩,
  ⟨632, 544, 8, 10, 72⟩,
  ⟨632, 552, 8, 10, 86⟩,
  ⟨632, 576, 8, 10, 72⟩,
  ⟨632, 584, 8, 10, 84⟩,
  ⟨632, 592, 8, 10, 86⟩]

theorem erdos1011PriceS10A6L7EdgeRange631Keys : erdos1011PriceS10A6L7EdgeRange631Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange631Domain 631 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange631Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange631Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange631 {R J : Nat}
    (hR : 631 ≤ R ∧ R < 633) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange631Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange631Keys erdos1011PriceS10A6L7EdgeRange631Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange631
