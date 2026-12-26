import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range252Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range252Table : List Erdos1011PriceWitness := [
  ⟨252, 4, 6, 6, 44⟩,
  ⟨252, 8, 6, 6, 44⟩,
  ⟨252, 16, 6, 6, 44⟩,
  ⟨252, 20, 6, 8, 70⟩,
  ⟨252, 32, 6, 6, 44⟩,
  ⟨252, 36, 6, 8, 70⟩,
  ⟨252, 40, 6, 8, 70⟩,
  ⟨252, 64, 6, 6, 44⟩,
  ⟨252, 68, 6, 8, 70⟩,
  ⟨252, 72, 6, 8, 70⟩,
  ⟨252, 80, 6, 8, 70⟩,
  ⟨252, 84, 6, 8, 88⟩,
  ⟨252, 128, 6, 6, 44⟩,
  ⟨252, 132, 6, 6, 70⟩,
  ⟨252, 136, 6, 8, 70⟩,
  ⟨252, 144, 6, 8, 70⟩,
  ⟨252, 148, 6, 8, 86⟩,
  ⟨252, 160, 6, 8, 70⟩,
  ⟨252, 164, 6, 8, 86⟩,
  ⟨252, 168, 6, 8, 88⟩,
  ⟨253, 1, 6, 2, 48⟩,
  ⟨253, 4, 6, 4, 50⟩,
  ⟨253, 5, 6, 4, 80⟩,
  ⟨253, 8, 6, 6, 50⟩,
  ⟨253, 9, 6, 6, 80⟩,
  ⟨253, 16, 6, 6, 50⟩,
  ⟨253, 17, 6, 6, 80⟩,
  ⟨253, 20, 6, 6, 82⟩,
  ⟨253, 21, 6, 6, 102⟩,
  ⟨253, 32, 6, 6, 50⟩,
  ⟨253, 33, 6, 6, 80⟩,
  ⟨253, 36, 6, 6, 82⟩,
  ⟨253, 37, 6, 6, 102⟩,
  ⟨253, 40, 5, 8, 82⟩,
  ⟨253, 41, 4, 8, 100⟩,
  ⟨253, 64, 6, 6, 50⟩,
  ⟨253, 65, 6, 6, 80⟩,
  ⟨253, 68, 6, 6, 82⟩,
  ⟨253, 69, 6, 6, 102⟩,
  ⟨253, 72, 4, 8, 82⟩,
  ⟨253, 73, 4, 8, 98⟩,
  ⟨253, 80, 5, 8, 82⟩,
  ⟨253, 81, 4, 8, 100⟩,
  ⟨253, 84, 4, 8, 100⟩,
  ⟨253, 85, 4, 8, 110⟩,
  ⟨253, 128, 6, 4, 50⟩,
  ⟨253, 129, 6, 4, 80⟩,
  ⟨253, 132, 6, 6, 80⟩,
  ⟨253, 133, 6, 6, 100⟩,
  ⟨253, 136, 6, 6, 82⟩,
  ⟨253, 137, 6, 6, 102⟩,
  ⟨253, 144, 6, 6, 82⟩,
  ⟨253, 145, 6, 6, 102⟩,
  ⟨253, 148, 5, 8, 102⟩,
  ⟨253, 149, 5, 8, 112⟩,
  ⟨253, 160, 6, 6, 82⟩,
  ⟨253, 161, 6, 6, 102⟩,
  ⟨253, 164, 5, 8, 102⟩,
  ⟨253, 165, 5, 8, 112⟩,
  ⟨253, 168, 4, 8, 100⟩,
  ⟨253, 169, 4, 8, 110⟩]

theorem erdos1011PriceS10A5L9Range252Keys : erdos1011PriceS10A5L9Range252Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range252Domain 252 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range252Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range252Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range252 {R J : Nat}
    (hR : 252 ≤ R ∧ R < 254) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range252Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range252Keys erdos1011PriceS10A5L9Range252Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range252
