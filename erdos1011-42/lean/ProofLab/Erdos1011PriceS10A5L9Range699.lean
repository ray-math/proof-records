import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range699Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range699Table : List Erdos1011PriceWitness := [
  ⟨699, 1, 6, 4, 46⟩,
  ⟨699, 2, 6, 4, 46⟩,
  ⟨699, 8, 6, 4, 46⟩,
  ⟨699, 9, 5, 6, 76⟩,
  ⟨699, 10, 5, 6, 78⟩,
  ⟨699, 16, 6, 6, 46⟩,
  ⟨699, 17, 4, 6, 72⟩,
  ⟨699, 18, 4, 6, 72⟩,
  ⟨699, 32, 6, 4, 46⟩,
  ⟨699, 33, 5, 6, 76⟩,
  ⟨699, 34, 5, 6, 76⟩,
  ⟨699, 40, 5, 6, 76⟩,
  ⟨699, 41, 4, 6, 90⟩,
  ⟨699, 42, 4, 6, 94⟩,
  ⟨699, 128, 6, 2, 44⟩,
  ⟨699, 129, 6, 4, 76⟩,
  ⟨699, 130, 6, 4, 74⟩,
  ⟨699, 136, 6, 4, 74⟩,
  ⟨699, 137, 4, 6, 92⟩,
  ⟨699, 138, 4, 6, 94⟩,
  ⟨699, 144, 4, 6, 72⟩,
  ⟨699, 145, 4, 6, 88⟩,
  ⟨699, 146, 4, 6, 86⟩,
  ⟨699, 160, 6, 4, 76⟩,
  ⟨699, 161, 4, 6, 94⟩,
  ⟨699, 162, 4, 6, 92⟩,
  ⟨699, 168, 4, 6, 92⟩,
  ⟨699, 169, 4, 6, 100⟩,
  ⟨699, 170, 4, 6, 102⟩,
  ⟨699, 512, 6, 6, 46⟩,
  ⟨699, 513, 4, 6, 72⟩,
  ⟨699, 514, 4, 6, 72⟩,
  ⟨699, 520, 4, 6, 72⟩,
  ⟨699, 521, 4, 8, 86⟩,
  ⟨699, 522, 4, 8, 88⟩,
  ⟨699, 528, 4, 8, 66⟩,
  ⟨699, 529, 3, 8, 82⟩,
  ⟨699, 530, 3, 8, 80⟩,
  ⟨699, 544, 4, 6, 72⟩,
  ⟨699, 545, 4, 8, 86⟩,
  ⟨699, 546, 4, 8, 86⟩,
  ⟨699, 552, 4, 8, 86⟩,
  ⟨699, 553, 4, 8, 92⟩,
  ⟨699, 554, 4, 8, 96⟩,
  ⟨699, 640, 4, 6, 72⟩,
  ⟨699, 641, 4, 6, 88⟩,
  ⟨699, 642, 4, 6, 86⟩,
  ⟨699, 648, 4, 6, 86⟩,
  ⟨699, 649, 4, 8, 94⟩,
  ⟨699, 650, 4, 8, 96⟩,
  ⟨699, 656, 4, 8, 82⟩,
  ⟨699, 657, 3, 8, 91⟩,
  ⟨699, 658, 3, 8, 87⟩,
  ⟨699, 672, 4, 6, 88⟩,
  ⟨699, 673, 4, 8, 96⟩,
  ⟨699, 674, 4, 8, 94⟩,
  ⟨699, 680, 4, 8, 94⟩,
  ⟨699, 681, 4, 8, 96⟩,
  ⟨699, 682, 4, 8, 98⟩]

theorem erdos1011PriceS10A5L9Range699Keys : erdos1011PriceS10A5L9Range699Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range699Domain 699 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range699Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range699Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range699 {R J : Nat}
    (hR : 699 ≤ R ∧ R < 700) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range699Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range699Keys erdos1011PriceS10A5L9Range699Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range699
