import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range493Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range493Table : List Erdos1011PriceWitness := [
  ⟨493, 1, 6, 4, 48⟩,
  ⟨493, 4, 6, 4, 48⟩,
  ⟨493, 5, 6, 6, 80⟩,
  ⟨493, 8, 6, 4, 48⟩,
  ⟨493, 9, 6, 6, 78⟩,
  ⟨493, 32, 6, 4, 48⟩,
  ⟨493, 33, 6, 6, 78⟩,
  ⟨493, 36, 6, 6, 78⟩,
  ⟨493, 37, 6, 6, 100⟩,
  ⟨493, 40, 6, 6, 80⟩,
  ⟨493, 41, 6, 6, 100⟩,
  ⟨493, 64, 6, 6, 48⟩,
  ⟨493, 65, 6, 6, 80⟩,
  ⟨493, 68, 6, 6, 80⟩,
  ⟨493, 69, 4, 8, 98⟩,
  ⟨493, 72, 6, 6, 80⟩,
  ⟨493, 73, 4, 8, 96⟩,
  ⟨493, 128, 6, 6, 48⟩,
  ⟨493, 129, 6, 6, 80⟩,
  ⟨493, 132, 6, 6, 80⟩,
  ⟨493, 133, 4, 8, 100⟩,
  ⟨493, 136, 6, 6, 80⟩,
  ⟨493, 137, 4, 8, 98⟩,
  ⟨493, 160, 6, 6, 80⟩,
  ⟨493, 161, 4, 8, 98⟩,
  ⟨493, 164, 4, 8, 98⟩,
  ⟨493, 165, 4, 8, 108⟩,
  ⟨493, 168, 4, 8, 100⟩,
  ⟨493, 169, 4, 8, 108⟩,
  ⟨493, 256, 6, 6, 48⟩,
  ⟨493, 260, 6, 6, 80⟩,
  ⟨493, 264, 6, 6, 80⟩,
  ⟨493, 288, 6, 6, 80⟩,
  ⟨493, 292, 4, 8, 96⟩,
  ⟨493, 296, 4, 8, 98⟩,
  ⟨493, 320, 4, 8, 76⟩,
  ⟨493, 324, 4, 8, 92⟩,
  ⟨493, 328, 4, 8, 92⟩,
  ⟨494, 2, 6, 4, 48⟩,
  ⟨494, 4, 6, 6, 48⟩,
  ⟨494, 8, 6, 4, 48⟩,
  ⟨494, 10, 6, 6, 78⟩,
  ⟨494, 32, 6, 4, 48⟩,
  ⟨494, 34, 6, 6, 78⟩,
  ⟨494, 36, 6, 6, 80⟩,
  ⟨494, 40, 6, 6, 80⟩,
  ⟨494, 42, 6, 6, 100⟩,
  ⟨494, 64, 6, 6, 48⟩,
  ⟨494, 66, 6, 6, 80⟩,
  ⟨494, 68, 4, 8, 76⟩,
  ⟨494, 72, 6, 6, 80⟩,
  ⟨494, 74, 4, 8, 98⟩,
  ⟨494, 128, 6, 6, 48⟩,
  ⟨494, 130, 6, 6, 80⟩,
  ⟨494, 132, 4, 8, 76⟩,
  ⟨494, 136, 6, 6, 80⟩,
  ⟨494, 138, 4, 8, 98⟩,
  ⟨494, 160, 6, 6, 80⟩,
  ⟨494, 162, 4, 8, 98⟩,
  ⟨494, 164, 4, 8, 92⟩,
  ⟨494, 168, 4, 8, 100⟩,
  ⟨494, 170, 4, 8, 108⟩,
  ⟨494, 256, 6, 4, 48⟩,
  ⟨494, 258, 6, 6, 80⟩,
  ⟨494, 260, 6, 6, 80⟩,
  ⟨494, 264, 6, 6, 78⟩,
  ⟨494, 266, 6, 6, 100⟩,
  ⟨494, 288, 6, 6, 78⟩,
  ⟨494, 290, 6, 6, 100⟩,
  ⟨494, 292, 4, 8, 96⟩,
  ⟨494, 296, 6, 6, 100⟩,
  ⟨494, 298, 5, 8, 112⟩,
  ⟨494, 320, 6, 6, 80⟩,
  ⟨494, 322, 4, 8, 100⟩,
  ⟨494, 324, 4, 8, 92⟩,
  ⟨494, 328, 4, 8, 98⟩,
  ⟨494, 330, 4, 8, 108⟩]

theorem erdos1011PriceS10A5L9Range493Keys : erdos1011PriceS10A5L9Range493Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range493Domain 493 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range493Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range493Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range493 {R J : Nat}
    (hR : 493 ≤ R ∧ R < 495) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range493Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range493Keys erdos1011PriceS10A5L9Range493Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range493
