/*
SAT SOLVER COM GRAPH COLORING PROBLEM
====================================

Este programa resolve o problema de coloracao de grafos usando SAT solving.
O Graph Coloring Problem é transformado em uma fórmula CNF que é entao
resolvida pelo SAT solver.

COMO USAR:
1. Compile o programa
2. Execute e escolha entre resolver CNF diretamente ou Graph Coloring
3. Para Graph Coloring, forneca a matriz de adjacência e número de cores

*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

//definicões dos máximos
#define MAX_LIT 500
#define MAX_CLAU 1000
#define MAX_VERTICES 50

//definir termos
#define SAT 1
#define UNSAT 0
#define UNDEFINED 2

//struct de uma cláusula
typedef struct Clausula {
    int literais[MAX_LIT];
    int tamanho;
} Clausula;

//estrutura do conjunto de cláusulas (CNF)
typedef struct CNF {
    Clausula clausulas[MAX_CLAU];
    int num_clausulas;
    int num_literais;
} CNF;

//estrutura da árvore
typedef struct Arvr {
    int variavel;
    int atribuicoes[MAX_LIT];
    struct Arvr* esquerda;
    struct Arvr* direita;
} Arvr;

// ========== FUNcÕES DO SAT SOLVER ==========

void ler_arquivo_cnf(const char* nome_arquivo, CNF* problema) {
    FILE* arquivo = fopen(nome_arquivo, "r");
    if (!arquivo) {
        printf("Erro na abertura do arquivo CNF\n");
        exit(1);
    }

    char linha[256];
    int idx_clausula = 0;

    while (fgets(linha, sizeof(linha), arquivo)) {
        if (linha[0] == 'c') 
            continue;

        if (linha[0] == 'p') {
            sscanf(linha, "p cnf %d %d", &problema->num_literais, &problema->num_clausulas);
            continue;
        }

        Clausula c = {0};
        char *token = strtok(linha, " ");
        
        while (token != NULL) {
            int literal = atoi(token);
            if (literal == 0)
                break;
            c.literais[c.tamanho++] = literal;
            token = strtok(NULL, " ");
        }

        problema->clausulas[idx_clausula++] = c;
    }

    fclose(arquivo);
}

int avaliar_cnf(CNF* cnf, int atribuicoes[]) {
    int todas_clausulas_satisfeitas = 1;

    for (int i = 0; i < cnf->num_clausulas; i++) {
        Clausula *clausula = &cnf->clausulas[i];
        int clausula_satisfeita = 0;
        int possui_variavel_indefinida = 0;

        for (int j = 0; j < clausula->tamanho; j++) {
            int literal = clausula->literais[j];
            int indice_variavel = abs(literal);
            int valor_atribuido = atribuicoes[indice_variavel];

            if (valor_atribuido == 0) {
                possui_variavel_indefinida = 1;
            } else if ((literal > 0 && valor_atribuido == 1) || (literal < 0 && valor_atribuido == -1)) {
                clausula_satisfeita = 1;
                break;
            }
        }

        if (!clausula_satisfeita && !possui_variavel_indefinida) {
            return UNSAT; //a cláusula é falsa
        }

        if (!clausula_satisfeita && possui_variavel_indefinida) {
            todas_clausulas_satisfeitas = 0;
        }
    }

    return todas_clausulas_satisfeitas ? SAT : UNDEFINED;
}

int solver_sat(Arvr *nodo, CNF *cnf, int solucao[]) {
    int resultado = avaliar_cnf(cnf, nodo->atribuicoes);

    if (resultado == SAT) {
        memcpy(solucao, nodo->atribuicoes, sizeof(int) * (cnf->num_literais + 1));
        return SAT;
    }

    if (resultado == UNSAT) {
        return UNSAT;
    }

    //encontrar a próxima variável indefinida
    int variavel_livre = -1;
    for (int i = 1; i <= cnf->num_literais; i++) {
        if (nodo->atribuicoes[i] == 0) {
            variavel_livre = i;
            break;
        }
    }

    if (variavel_livre == -1) {
        return UNSAT; //nao há mais variáveis para atribuir
    }

    //tentar atribuir verdadeiro
    Arvr *ramo_verdadeiro = malloc(sizeof(Arvr));
    memcpy(ramo_verdadeiro->atribuicoes, nodo->atribuicoes, sizeof(int) * MAX_LIT);
    ramo_verdadeiro->atribuicoes[variavel_livre] = 1;
    ramo_verdadeiro->esquerda = NULL;
    ramo_verdadeiro->direita = NULL;

    if (solver_sat(ramo_verdadeiro, cnf, solucao) == SAT) {
        free(ramo_verdadeiro);
        return SAT;
    }

    free(ramo_verdadeiro);

    //tentar atribuir falso
    Arvr *ramo_falso = malloc(sizeof(Arvr));
    memcpy(ramo_falso->atribuicoes, nodo->atribuicoes, sizeof(int) * MAX_LIT);
    ramo_falso->atribuicoes[variavel_livre] = -1;
    ramo_falso->esquerda = NULL;
    ramo_falso->direita = NULL;

    if (solver_sat(ramo_falso, cnf, solucao) == SAT) {
        free(ramo_falso);
        return SAT;
    }

    free(ramo_falso);
    return UNSAT;
}

// ========== FUNCÕES DO GRAPH COLORING PROBLEM ==========

//mapeia vértice e cor para variável SAT
//variável x_{v,c} = verdadeiro se vértice v tem cor c
int var_gcp(int vertice, int cor, int num_cores) {
    return vertice * num_cores + cor + 1;
}

//adiciona uma cláusula ao CNF
void adicionar_clausula(CNF* cnf, int literais[], int tamanho) {
    for (int i = 0; i < tamanho; i++) {
        cnf->clausulas[cnf->num_clausulas].literais[i] = literais[i];
    }
    cnf->clausulas[cnf->num_clausulas].tamanho = tamanho;
    cnf->num_clausulas++;
}

//transforma o problema de Graph Coloring em CNF
void gcp_para_cnf(int adj[MAX_VERTICES][MAX_VERTICES], int num_vertices, int num_cores, CNF* cnf) {
    cnf->num_clausulas = 0;
    cnf->num_literais = num_vertices * num_cores;
    
    printf("Transformando Graph Coloring em CNF...\n");
    printf("Variáveis: %d (vértices: %d, cores: %d)\n", cnf->num_literais, num_vertices, num_cores);
    
    //regra 1: Cada vértice deve ter pelo menos uma cor
    for (int v = 0; v < num_vertices; v++) {
        int clausula[MAX_VERTICES];
        for (int c = 0; c < num_cores; c++) {
            clausula[c] = var_gcp(v, c, num_cores);
        }
        adicionar_clausula(cnf, clausula, num_cores);
    }
    
    //regra 2: Cada vértice tem no máximo uma cor
    for (int v = 0; v < num_vertices; v++) {
        for (int c1 = 0; c1 < num_cores; c1++) {
            for (int c2 = c1 + 1; c2 < num_cores; c2++) {
                int clausula[2];
                clausula[0] = -var_gcp(v, c1, num_cores);
                clausula[1] = -var_gcp(v, c2, num_cores);
                adicionar_clausula(cnf, clausula, 2);
            }
        }
    }
    
    //regra 3: Vértices adjacentes nao podem ter a mesma cor
    for (int v1 = 0; v1 < num_vertices; v1++) {
        for (int v2 = v1 + 1; v2 < num_vertices; v2++) {
            if (adj[v1][v2] == 1) {
                for (int c = 0; c < num_cores; c++) {
                    int clausula[2];
                    clausula[0] = -var_gcp(v1, c, num_cores);
                    clausula[1] = -var_gcp(v2, c, num_cores);
                    adicionar_clausula(cnf, clausula, 2);
                }
            }
        }
    }
    
    printf("CNF gerado com %d clausulas\n\n", cnf->num_clausulas);
}

void resolver_graph_coloring() {
    int num_vertices, num_cores;
    int adj[MAX_VERTICES][MAX_VERTICES];
    
    printf("=== GRAPH COLORING PROBLEM ===\n\n");
    
    printf("Digite o numero de vertices do grafo: ");
    scanf("%d", &num_vertices);
    
    if (num_vertices > MAX_VERTICES) {
        printf("Numero de vértices muito grande! Maximo: %d\n", MAX_VERTICES);
        return;
    }
    
    printf("\nDigite a matriz de adjacencia (%dx%d):\n", num_vertices, num_vertices);
    printf("Use 1 para arestas conectadas e 0 para nao conectadas:\n");
    
    //inicializar matriz
    for (int i = 0; i < num_vertices; i++) {
        for (int j = 0; j < num_vertices; j++) {
            adj[i][j] = 0;
        }
    }
    
    for (int i = 0; i < num_vertices; i++) {
        printf("Linha %d: ", i);
        for (int j = 0; j < num_vertices; j++) {
            scanf("%d", &adj[i][j]);
            //garantir simetria (grafo sem direcionamento)
            adj[j][i] = adj[i][j];
        }
    }
    
    printf("\nDigite o número de cores: ");
    scanf("%d", &num_cores);
    
    //mostrar grafo
    printf("\nGrafo informado:\n");
    printf("Vertices: %d\n", num_vertices);
    printf("Cores disponíveis: %d\n", num_cores);
    printf("Matriz de adjacência:\n");
    for (int i = 0; i < num_vertices; i++) {
        for (int j = 0; j < num_vertices; j++) {
            printf("%d ", adj[i][j]);
        }
        printf("\n");
    }
    printf("\n");
    
    //transformar em CNF
    CNF problema = {0};
    gcp_para_cnf(adj, num_vertices, num_cores, &problema);
    
    //resolver usando SAT solver
    Arvr raiz = {0};
    raiz.esquerda = NULL;   
    raiz.direita = NULL;
    
    for (int i = 0; i <= problema.num_literais; i++) {
        raiz.atribuicoes[i] = 0;
    }
    
    int solucao[MAX_LIT] = {0};
    
    printf("Resolvendo com SAT solver...\n");
    
    if (solver_sat(&raiz, &problema, solucao)) {
        printf("\n===== POSSÍVEL COLORIR COM %d CORES =====\n\n", num_cores);
        printf("Solucao encontrada:\n");
        printf("Vertice -> Cor\n");
        printf("---------------\n");
        
        for (int v = 0; v < num_vertices; v++) {
            for (int c = 0; c < num_cores; c++) {
                int var_id = var_gcp(v, c, num_cores);
                if (solucao[var_id] == 1) {
                    printf("   %d    -> %d\n", v, c);
                    break;
                }
            }
        }
        
        //verificar solucao
        printf("\nVerificando solucao...\n");
        int valida = 1;
        for (int v1 = 0; v1 < num_vertices && valida; v1++) {
            for (int v2 = v1 + 1; v2 < num_vertices && valida; v2++) {
                if (adj[v1][v2] == 1) {
                    int cor_v1 = -1, cor_v2 = -1;
                    for (int c = 0; c < num_cores; c++) {
                        if (solucao[var_gcp(v1, c, num_cores)] == 1) cor_v1 = c;
                        if (solucao[var_gcp(v2, c, num_cores)] == 1) cor_v2 = c;
                    }
                    if (cor_v1 == cor_v2) {
                        printf("ERRO: Vertices adjacentes %d e %d têm a mesma cor %d\n", v1, v2, cor_v1);
                        valida = 0;
                    }
                }
            }
        }
        if (valida) {
            printf("Solucao válida! ✓\n");
        }
        
    } else {
        printf("\n===== NaO É POSSÍVEL COLORIR COM %d CORES =====\n", num_cores);
        printf("Tente com mais cores ou verifique se o grafo está correto.\n");
    }
}

void resolver_cnf_arquivo() {
    CNF problema = {0};
    char arquivo[100];
    
    printf("=== RESOLVER ARQUIVO CNF ===\n\n");
    printf("Digite o nome do arquivo (com extensao .cnf): ");
    
    //limpar buffer
    int c;
    while ((c = getchar()) != '\n' && c != EOF);
    
    fgets(arquivo, sizeof(arquivo), stdin);
    arquivo[strcspn(arquivo, "\n")] = 0; //remove \n
    
    ler_arquivo_cnf(arquivo, &problema);
    
    Arvr raiz = {0};
    raiz.esquerda = NULL;
    raiz.direita = NULL;
    
    for (int i = 0; i <= problema.num_literais; i++) {
        raiz.atribuicoes[i] = 0;
    }
    
    int solucao[MAX_LIT] = {0};
    
    if (solver_sat(&raiz, &problema, solucao)) {
        printf("\n===== SATISFATIVEL! =====\n\n");
        printf("Solucao encontrada:\n");
        printf("Literal - Valor\n");
        printf("-----------------\n");
        
        for (int i = 1; i <= problema.num_literais; i++) {
            printf("%5d   - %3d\n", i, solucao[i] == 1 ? 1 : 0);
        }
    } else {
        printf("\n===== INSATISFATIVEL! =====\n");
    }
}

int main() {
    int opcao;
    
    printf("====================================\n");
    printf("    SAT SOLVER & GRAPH COLORING    \n");
    printf("====================================\n\n");
    
    printf("Escolha uma opcao:\n");
    printf("1 - Resolver arquivo CNF\n");
    printf("2 - Graph Coloring Problem\n");
    printf("Opcao: ");
    
    scanf("%d", &opcao);
    printf("\n");
    
    switch (opcao) {
        case 1:
            resolver_cnf_arquivo();
            break;
        case 2:
            resolver_graph_coloring();
            break;
        default:
            printf("Opcao inválida!\n");
            break;
    }
    
    main();
    return 0;
}