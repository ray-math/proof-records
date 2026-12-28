import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range631Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range631Table : List Erdos1011PriceWitness := [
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
  ⟨631, 533, 5, 10, 118⟩,
  ⟨631, 544, 6, 8, 84⟩,
  ⟨631, 545, 4, 10, 104⟩,
  ⟨631, 546, 4, 10, 102⟩,
  ⟨631, 548, 6, 8, 106⟩,
  ⟨631, 549, 4, 10, 112⟩,
  ⟨631, 576, 6, 8, 84⟩,
  ⟨631, 578, 4, 10, 104⟩,
  ⟨631, 580, 6, 8, 106⟩,
  ⟨631, 592, 6, 8, 106⟩,
  ⟨631, 594, 4, 10, 112⟩,
  ⟨631, 596, 5, 10, 118⟩,
  ⟨632, 8, 8, 8, 46⟩,
  ⟨632, 16, 8, 8, 46⟩,
  ⟨632, 32, 8, 8, 46⟩,
  ⟨632, 40, 8, 10, 72⟩,
  ⟨632, 64, 8, 8, 46⟩,
  ⟨632, 72, 8, 8, 72⟩,
  ⟨632, 80, 8, 10, 72⟩,
  ⟨632, 512, 8, 8, 46⟩,
  ⟨632, 520, 8, 10, 72⟩,
  ⟨632, 528, 8, 10, 70⟩,
  ⟨632, 544, 8, 10, 70⟩,
  ⟨632, 552, 8, 10, 80⟩,
  ⟨632, 576, 8, 10, 72⟩,
  ⟨632, 584, 8, 10, 82⟩,
  ⟨632, 592, 8, 10, 80⟩]

theorem erdos1011PriceS10A5L7Range631Keys : erdos1011PriceS10A5L7Range631Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range631Domain 631 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range631Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range631Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range631 {R J : Nat}
    (hR : 631 ≤ R ∧ R < 633) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range631Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range631Keys erdos1011PriceS10A5L7Range631Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range631
