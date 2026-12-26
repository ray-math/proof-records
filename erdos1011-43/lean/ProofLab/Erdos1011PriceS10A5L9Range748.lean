import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range748Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range748Table : List Erdos1011PriceWitness := [
  ⟨748, 4, 6, 6, 40⟩,
  ⟨748, 8, 6, 4, 40⟩,
  ⟨748, 32, 6, 4, 40⟩,
  ⟨748, 36, 6, 6, 64⟩,
  ⟨748, 40, 6, 6, 66⟩,
  ⟨748, 64, 6, 6, 40⟩,
  ⟨748, 68, 6, 8, 66⟩,
  ⟨748, 72, 6, 6, 66⟩,
  ⟨748, 128, 6, 6, 40⟩,
  ⟨748, 132, 6, 6, 66⟩,
  ⟨748, 136, 6, 6, 64⟩,
  ⟨748, 160, 6, 6, 64⟩,
  ⟨748, 164, 6, 6, 80⟩,
  ⟨748, 168, 6, 6, 82⟩,
  ⟨748, 512, 6, 6, 40⟩,
  ⟨748, 516, 6, 8, 66⟩,
  ⟨748, 520, 6, 6, 66⟩,
  ⟨748, 544, 6, 6, 66⟩,
  ⟨748, 548, 4, 8, 78⟩,
  ⟨748, 552, 4, 8, 82⟩,
  ⟨748, 576, 4, 8, 62⟩,
  ⟨748, 580, 4, 8, 74⟩,
  ⟨748, 584, 4, 8, 74⟩,
  ⟨748, 640, 6, 8, 66⟩,
  ⟨748, 644, 4, 8, 78⟩,
  ⟨748, 648, 4, 8, 78⟩,
  ⟨748, 672, 4, 8, 78⟩,
  ⟨748, 676, 4, 8, 82⟩,
  ⟨748, 680, 4, 8, 86⟩]

theorem erdos1011PriceS10A5L9Range748Keys : erdos1011PriceS10A5L9Range748Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range748Domain 748 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range748Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range748Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range748 {R J : Nat}
    (hR : 748 ≤ R ∧ R < 749) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range748Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range748Keys erdos1011PriceS10A5L9Range748Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range748
