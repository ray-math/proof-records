import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange699Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange699Table : List Erdos1011PriceWitness := [
  ⟨699, 1, 6, 4, 48⟩,
  ⟨699, 2, 6, 4, 48⟩,
  ⟨699, 8, 6, 4, 48⟩,
  ⟨699, 9, 6, 6, 78⟩,
  ⟨699, 10, 6, 6, 80⟩,
  ⟨699, 16, 6, 6, 48⟩,
  ⟨699, 17, 6, 6, 80⟩,
  ⟨699, 18, 6, 6, 80⟩,
  ⟨699, 32, 6, 4, 48⟩,
  ⟨699, 33, 6, 6, 80⟩,
  ⟨699, 34, 6, 6, 78⟩,
  ⟨699, 40, 6, 6, 78⟩,
  ⟨699, 41, 6, 6, 100⟩,
  ⟨699, 42, 6, 6, 100⟩,
  ⟨699, 128, 6, 6, 48⟩,
  ⟨699, 129, 6, 6, 80⟩,
  ⟨699, 130, 6, 6, 80⟩,
  ⟨699, 136, 6, 6, 80⟩,
  ⟨699, 137, 4, 8, 98⟩,
  ⟨699, 138, 4, 8, 100⟩,
  ⟨699, 144, 4, 8, 76⟩,
  ⟨699, 145, 4, 8, 92⟩,
  ⟨699, 146, 4, 8, 92⟩,
  ⟨699, 160, 6, 6, 80⟩,
  ⟨699, 161, 4, 8, 100⟩,
  ⟨699, 162, 4, 8, 98⟩,
  ⟨699, 168, 4, 8, 98⟩,
  ⟨699, 169, 4, 8, 108⟩,
  ⟨699, 170, 4, 8, 108⟩,
  ⟨699, 512, 6, 6, 48⟩,
  ⟨699, 513, 6, 6, 80⟩,
  ⟨699, 514, 6, 6, 80⟩,
  ⟨699, 520, 6, 6, 80⟩,
  ⟨699, 521, 4, 8, 98⟩,
  ⟨699, 522, 4, 8, 100⟩,
  ⟨699, 528, 4, 8, 76⟩,
  ⟨699, 529, 4, 8, 92⟩,
  ⟨699, 530, 4, 8, 92⟩,
  ⟨699, 544, 6, 6, 80⟩,
  ⟨699, 545, 4, 8, 100⟩,
  ⟨699, 546, 4, 8, 98⟩,
  ⟨699, 552, 4, 8, 98⟩,
  ⟨699, 553, 4, 8, 108⟩,
  ⟨699, 554, 4, 8, 108⟩,
  ⟨699, 640, 4, 8, 76⟩,
  ⟨699, 641, 4, 8, 92⟩,
  ⟨699, 642, 4, 8, 92⟩,
  ⟨699, 648, 4, 8, 92⟩,
  ⟨699, 649, 4, 8, 102⟩,
  ⟨699, 650, 4, 10, 104⟩,
  ⟨699, 656, 4, 10, 88⟩,
  ⟨699, 657, 3, 10, 97⟩,
  ⟨699, 658, 3, 10, 97⟩,
  ⟨699, 672, 4, 8, 92⟩,
  ⟨699, 673, 4, 10, 104⟩,
  ⟨699, 674, 4, 8, 102⟩,
  ⟨699, 680, 4, 8, 102⟩,
  ⟨699, 681, 4, 10, 106⟩,
  ⟨699, 682, 4, 10, 106⟩]

theorem erdos1011PriceS10A6L7EdgeRange699Keys : erdos1011PriceS10A6L7EdgeRange699Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange699Domain 699 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange699Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange699Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange699 {R J : Nat}
    (hR : 699 ≤ R ∧ R < 700) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange699Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange699Keys erdos1011PriceS10A6L7EdgeRange699Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange699
