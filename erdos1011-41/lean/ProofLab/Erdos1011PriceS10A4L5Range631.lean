import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range631Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range631Table : List Erdos1011PriceWitness := [
  ⟨631, 1, 6, 6, 52⟩,
  ⟨631, 2, 6, 6, 52⟩,
  ⟨631, 4, 6, 4, 52⟩,
  ⟨631, 5, 6, 6, 84⟩,
  ⟨631, 16, 6, 4, 52⟩,
  ⟨631, 18, 6, 6, 84⟩,
  ⟨631, 20, 6, 6, 84⟩,
  ⟨631, 32, 6, 6, 52⟩,
  ⟨631, 33, 6, 8, 82⟩,
  ⟨631, 34, 6, 8, 82⟩,
  ⟨631, 36, 6, 6, 84⟩,
  ⟨631, 37, 6, 8, 102⟩,
  ⟨631, 48, 6, 6, 84⟩,
  ⟨631, 50, 6, 8, 102⟩,
  ⟨631, 52, 6, 8, 104⟩,
  ⟨631, 64, 6, 6, 52⟩,
  ⟨631, 65, 6, 8, 82⟩,
  ⟨631, 66, 6, 8, 82⟩,
  ⟨631, 68, 6, 6, 84⟩,
  ⟨631, 69, 6, 8, 102⟩,
  ⟨631, 80, 6, 6, 84⟩,
  ⟨631, 82, 6, 8, 102⟩,
  ⟨631, 84, 6, 8, 104⟩,
  ⟨631, 96, 6, 8, 82⟩,
  ⟨631, 97, 4, 8, 96⟩,
  ⟨631, 98, 4, 8, 96⟩,
  ⟨631, 100, 6, 8, 102⟩,
  ⟨631, 101, 4, 8, 102⟩,
  ⟨631, 112, 6, 8, 102⟩,
  ⟨631, 114, 4, 8, 102⟩,
  ⟨631, 116, 4, 8, 110⟩,
  ⟨631, 512, 6, 6, 52⟩,
  ⟨631, 513, 6, 8, 82⟩,
  ⟨631, 514, 6, 8, 82⟩,
  ⟨631, 516, 6, 6, 84⟩,
  ⟨631, 517, 6, 8, 102⟩,
  ⟨631, 528, 6, 6, 84⟩,
  ⟨631, 530, 6, 8, 102⟩,
  ⟨631, 532, 6, 8, 104⟩,
  ⟨631, 544, 6, 8, 82⟩,
  ⟨631, 545, 4, 8, 96⟩,
  ⟨631, 546, 4, 8, 96⟩,
  ⟨631, 548, 6, 8, 102⟩,
  ⟨631, 549, 4, 8, 102⟩,
  ⟨631, 560, 6, 8, 102⟩,
  ⟨631, 562, 4, 8, 102⟩,
  ⟨631, 564, 4, 8, 110⟩,
  ⟨631, 576, 6, 8, 82⟩,
  ⟨631, 577, 4, 8, 96⟩,
  ⟨631, 578, 4, 8, 96⟩,
  ⟨631, 580, 6, 8, 102⟩,
  ⟨631, 581, 4, 8, 102⟩,
  ⟨631, 592, 6, 8, 102⟩,
  ⟨631, 594, 4, 8, 102⟩,
  ⟨631, 596, 4, 8, 110⟩,
  ⟨631, 608, 4, 8, 96⟩,
  ⟨631, 609, 4, 8, 94⟩,
  ⟨631, 610, 4, 8, 94⟩,
  ⟨631, 612, 4, 8, 102⟩,
  ⟨631, 624, 4, 8, 102⟩]

theorem erdos1011PriceS10A4L5Range631Keys : erdos1011PriceS10A4L5Range631Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range631Domain 631 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range631Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range631Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range631 {R J : Nat}
    (hR : 631 ≤ R ∧ R < 632) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range631Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range631Keys erdos1011PriceS10A4L5Range631Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range631
