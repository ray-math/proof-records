import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range747Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range747Table : List Erdos1011PriceWitness := [
  ⟨747, 1, 6, 4, 46⟩,
  ⟨747, 2, 6, 4, 46⟩,
  ⟨747, 8, 6, 2, 44⟩,
  ⟨747, 9, 6, 4, 74⟩,
  ⟨747, 10, 6, 4, 76⟩,
  ⟨747, 32, 6, 4, 46⟩,
  ⟨747, 33, 5, 6, 76⟩,
  ⟨747, 34, 5, 6, 76⟩,
  ⟨747, 40, 6, 4, 76⟩,
  ⟨747, 41, 4, 6, 92⟩,
  ⟨747, 42, 4, 6, 94⟩,
  ⟨747, 64, 6, 6, 46⟩,
  ⟨747, 65, 4, 6, 72⟩,
  ⟨747, 66, 4, 6, 72⟩,
  ⟨747, 72, 4, 6, 72⟩,
  ⟨747, 73, 4, 6, 86⟩,
  ⟨747, 74, 4, 6, 88⟩,
  ⟨747, 128, 6, 4, 46⟩,
  ⟨747, 129, 5, 6, 78⟩,
  ⟨747, 130, 5, 6, 76⟩,
  ⟨747, 136, 6, 4, 74⟩,
  ⟨747, 137, 4, 6, 94⟩,
  ⟨747, 138, 4, 6, 92⟩,
  ⟨747, 160, 5, 6, 76⟩,
  ⟨747, 161, 4, 6, 94⟩,
  ⟨747, 162, 4, 6, 90⟩,
  ⟨747, 168, 4, 6, 92⟩,
  ⟨747, 169, 4, 6, 102⟩,
  ⟨747, 170, 4, 6, 100⟩,
  ⟨747, 512, 6, 6, 46⟩,
  ⟨747, 513, 4, 6, 72⟩,
  ⟨747, 514, 4, 6, 72⟩,
  ⟨747, 520, 4, 6, 72⟩,
  ⟨747, 521, 4, 6, 86⟩,
  ⟨747, 522, 4, 6, 88⟩,
  ⟨747, 544, 4, 6, 72⟩,
  ⟨747, 545, 4, 8, 86⟩,
  ⟨747, 546, 4, 8, 86⟩,
  ⟨747, 552, 4, 6, 88⟩,
  ⟨747, 553, 4, 8, 94⟩,
  ⟨747, 554, 4, 8, 96⟩,
  ⟨747, 576, 4, 8, 66⟩,
  ⟨747, 577, 3, 8, 80⟩,
  ⟨747, 578, 3, 8, 82⟩,
  ⟨747, 584, 4, 8, 82⟩,
  ⟨747, 585, 3, 8, 87⟩,
  ⟨747, 586, 3, 8, 91⟩,
  ⟨747, 640, 4, 6, 72⟩,
  ⟨747, 641, 4, 8, 88⟩,
  ⟨747, 642, 4, 8, 86⟩,
  ⟨747, 648, 4, 6, 86⟩,
  ⟨747, 649, 4, 8, 96⟩,
  ⟨747, 650, 4, 8, 94⟩,
  ⟨747, 672, 4, 8, 86⟩,
  ⟨747, 673, 4, 8, 96⟩,
  ⟨747, 674, 4, 8, 92⟩,
  ⟨747, 680, 4, 8, 94⟩,
  ⟨747, 681, 4, 8, 98⟩,
  ⟨747, 682, 4, 8, 96⟩]

theorem erdos1011PriceS10A5L9Range747Keys : erdos1011PriceS10A5L9Range747Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range747Domain 747 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range747Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range747Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range747 {R J : Nat}
    (hR : 747 ≤ R ∧ R < 748) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range747Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range747Keys erdos1011PriceS10A5L9Range747Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range747
